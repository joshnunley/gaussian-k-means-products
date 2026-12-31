import FiveFair
import FiveProducts
/-! **The frame which the plan returns**, and the transfer from the exposure to the data. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gmat fill stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type*} [MeasurableSpace Y] {Ω : Type*} [MeasurableSpace Ω]

/-- The marked score of the orientation `Q`. -/
def scored (e : Fin (r + 1) → Ev r) (w : Y → Ev r) (ω : Fin n → Y) (X : Fin n → Fin d → ℝ) (Q : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (toLp 2 (Qᵀ *ᵥ X l)) + ⟪w (ω l), toLp 2 (Qᵀ *ᵥ X l)⟫ - mean (top e))

/-- The matrix with given coefficients along the right directions. -/
def pileup (v : ℕ → Ev r) (p : ℕ) (R : ℕ → Fin d → ℝ) : Matrix (Fin d) (Fin r) ℝ := ∑ k ∈ Finset.range p, vecMulVec (R k) (v k).ofLp

/-- Some orientation. -/
def base (d r : ℕ) : Matrix (Fin d) (Fin r) ℝ := fun a b => if a.1 = b.1 then 1 else 0

theorem base_frame (h : r ≤ d) : (base d r)ᵀ * base d r = 1 := by
  ext a b
  rw [mul_apply, one_apply]
  rw [Finset.sum_eq_single ⟨a.1, a.2.trans_le h⟩]
  · simp [base, Fin.ext_iff]
  · intro c _ hc
    have : c.1 ≠ a.1 := fun k => hc (Fin.ext k)
    simp [base, this]
  · simp

open Classical in
/-- The output of the plan. -/
def deliver (v : ℕ → Ev r) (p : ℕ) (s : Ω × Past n d) : Matrix (Fin d) (Fin r) ℝ := if (pileup v p s.2.2.1)ᵀ * pileup v p s.2.2.1 = 1 then pileup v p s.2.2.1 else base d r

theorem pileup_meas (v : ℕ → Ev r) (p : ℕ) {α : Type*} [MeasurableSpace α] {R : α → ℕ → Fin d → ℝ} (hR : Measurable R) : Measurable fun x => pileup v p (R x) := by
  unfold pileup
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  simp only [Matrix.sum_apply, vecMulVec_apply]
  exact Finset.measurable_sum _ fun k _ => ((measurable_pi_apply a).comp ((measurable_pi_apply k).comp hR)).mul_const _

theorem deliver_meas (v : ℕ → Ev r) (p : ℕ) : Measurable (deliver (Ω := Ω) (n := n) (d := d) v p) := by
  have m : Measurable fun s : Ω × Past n d => pileup v p s.2.2.1 := pileup_meas v p measurable_snd.snd.fst
  unfold deliver
  refine Measurable.ite ?_ m measurable_const
  have mm := Access.Exposure.measurable_mmul (Access.Exposure.measurable_mtrans m) m
  have : MeasurableSet {s : Ω × Past n d | ∀ a b, ((pileup v p s.2.2.1)ᵀ * pileup v p s.2.2.1) a b = (1 : Mt r) a b} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => measurableSet_eq_fun (Access.Exposure.measurable_entry mm a b) measurable_const
  refine this.congr ?_
  ext s
  exact Matrix.ext_iff

theorem deliver_frame (h : r ≤ d) (v : ℕ → Ev r) (p : ℕ) (s : Ω × Past n d) : (deliver v p s)ᵀ * deliver v p s = 1 := by
  unfold deliver
  split_ifs with c
  · exact c
  · exact base_frame h

section fill
variable {q : ℕ → Expose.Query (Fin n) (Fin d)} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {v : ℕ → Ev r}

theorem pileup_frame (hv : gram v (Finset.range p) = 1) (hr : ∀ k < p, Expose.rgt q ξ k ≠ 0) : (pileup v p (Expose.rgt q ξ))ᵀ * pileup v p (Expose.rgt q ξ) = 1 := by
  unfold pileup
  rw [transpose_sum, Matrix.sum_mul, ← hv]
  unfold gram
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single k]
  · rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, (Expose.rgt_unit q ξ k).resolve_left (hr k (Finset.mem_range.mp hk)), one_smul]
  · intro j _ hj
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, Expose.rgt_orthogonal q ξ (Ne.symm hj), zero_smul]
    simp
  · exact fun h => absurd hk h

theorem pileup_image {N : ℕ} (hN : p ≤ N) (vz : ∀ k, p ≤ k → v k = 0) (X : Matrix (Fin n) (Fin d) ℝ) (l : Fin n) :
    toLp 2 ((pileup v p (Expose.rgt q ξ))ᵀ *ᵥ fill (Expose.sim q ξ N) X l) = rows q ξ N v l := by
  unfold rows pileup
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk => by rw [vz k (not_lt.mp fun l => hk (Finset.mem_range.mpr l)), smul_zero], transpose_sum, sum_mulVec, toLp_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  rw [transpose_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul]
  have a := congrFun (Expose.fill_right q ξ (hk'.trans_le hN) X) l
  change fill (Expose.sim q ξ N) X l ⬝ᵥ Expose.rgt q ξ k = _ at a
  rw [dotProduct_comm, a]; rfl

/-- What the plan returns on a completed matrix. -/
theorem deliver_fill (g : Plan Ω n) (ω : Ω) {N : ℕ} (hN : p ≤ N) (hv : gram v (Finset.range p) = 1) (vz : ∀ k, p ≤ k → v k = 0) (hr : ∀ k < p, Expose.rgt (g.query d ω) ξ k ≠ 0) (X : Matrix (Fin n) (Fin d) ℝ) :
    ∀ l, toLp 2 (((g.follow p (deliver v p) (deliver_meas v p)).result (2 * p) ω (fill (Expose.sim (g.query d ω) ξ N) X))ᵀ *ᵥ fill (Expose.sim (g.query d ω) ξ N) X l) = rows (g.query d ω) ξ N v l := by
  intro l
  rw [g.follow_result, g.past_fill ω ξ p N hN X]
  have e1 : pileup v p (keep p (Expose.rgt (g.query d ω) ξ)) = pileup v p (Expose.rgt (g.query d ω) ξ) :=
    Finset.sum_congr rfl fun k hk => by simp [keep, Finset.mem_range.mp hk]
  unfold deliver
  rw [if_pos (by change (pileup v p (keep p _))ᵀ * pileup v p (keep p _) = 1; rw [e1]; exact pileup_frame hv hr)]
  change toLp 2 ((pileup v p (keep p _))ᵀ *ᵥ _) = _
  rw [e1]
  exact pileup_image hN vz X l
end fill

/-- Events for the data are events for the exposure. -/
theorem carry_le (q : ℕ → Expose.Query (Fin n) (Fin d)) (N : ℕ) {S : Set (Fin n → Fin d → ℝ)} (hS : MeasurableSet S) :
    datalaw n d S ≤ noise (Fin n) (Fin d) {ξ | ¬ ∀ X, fill (Expose.sim q ξ N) X ∉ S} := by
  set bad := {ξ | ¬ ∀ X, fill (Expose.sim q ξ N) X ∉ S}
  have j := congrArg (Measure.map Prod.snd) (Expose.run_joint q N)
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd (by fun_prop)] at j
  have k : datalaw n d = ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))).map fun p => fill (Expose.sim q p.1 N) p.2 := by
    refine Eq.trans ?_ j
    exact (Measure.map_id (μ := gmat (Fin n) (Fin d))).symm
  rw [k]
  refine (Measure.map_apply (μ := (noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) (f := fun p => fill (Expose.sim q p.1 N) p.2) (by fun_prop) hS).le.trans ?_
  refine (measure_mono (t := bad ×ˢ univ) ?_).trans ?_
  · intro p hp
    exact ⟨fun f => f p.2 hp, mem_univ _⟩
  rw [Measure.prod_prod, measure_univ, mul_one]

theorem scored_meas {w : Y → Ev r} (hw : Measurable w) {Q : (Fin n → Y) × (Fin n → Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} (hQ : Measurable Q) : Measurable fun q => scored e w q.1 q.2 (Q q) := by
  have c : Continuous (top e) := by
    unfold top
    exact Continuous.finset_sup'_apply _ fun i _ => by fun_prop
  have m (l : Fin n) : Measurable fun q : (Fin n → Y) × (Fin n → Fin d → ℝ) => toLp 2 ((Q q)ᵀ *ᵥ q.2 l) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Access.Exposure.measurable_mvec (Access.Exposure.measurable_mtrans hQ) ((measurable_pi_apply l).comp measurable_snd))
  exact (Finset.measurable_sum _ fun l _ => ((c.measurable.comp (m l)).add ((hw.comp ((measurable_pi_apply l).comp measurable_fst)).inner (m l))).sub_const _).const_mul _

/-- Only the first vectors of a list matter. -/
theorem feasible_trim {L : Mt r} {v z : ℕ → Ev r} (f : Feasible e p L v z) : ∃ v' : ℕ → Ev r, (∀ k, p ≤ k → v' k = 0) ∧ Feasible e p L v' z ∧ tale p v' z = tale p v z := by
  let v' : ℕ → Ev r := fun k => if k < p then v k else 0
  have g (j) (hj : j ≤ p) : gram v' (Finset.range j) = gram v (Finset.range j) := gram_congr fun k hk => by simp [v', (Finset.mem_range.mp hk).trans_le hj]
  refine ⟨v', fun k hk => by simp [v', not_lt.mpr hk], ⟨by rw [g p le_rfl]; exact f.frame, fun j hj => by rw [g j hj.le]; exact f.predict j hj⟩, ?_⟩
  exact Finset.sum_congr rfl fun k hk => by simp [v', Finset.mem_range.mp hk]
end GaussianCenters
#print axioms GaussianCenters.deliver_fill
