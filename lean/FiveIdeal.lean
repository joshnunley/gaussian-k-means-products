import FiveSolid
/-! **One ideal row.** For a feasible list, orthonormal variables which predict the winner with the pairings of the list,
each a function of the mark, of independent signs and of the earlier Gaussian columns. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type*} [MeasurableSpace Y]

/-- Marks with second moment `L` and independent signs. The signs can be flipped one by one. -/
structure Seeds (ν : Measure Y) (w : Y → Ev r) (N : Y → ℕ → ℝ) (L : Mt r) (B : ℝ) : Prop where
  mw : Measurable w
  mN : ∀ j, Measurable fun y => N y j
  bw : ∀ y, ‖w y‖ ≤ B
  sN : ∀ y j, N y j ^ 2 = 1
  cen : ∀ a : Ev r, ∫ y, ⟪a, w y⟫ ∂ν = 0
  cov : ∀ a b : Ev r, ∫ y, ⟪a, w y⟫ * ⟪b, w y⟫ ∂ν = a.ofLp ⬝ᵥ L *ᵥ b.ofLp
  flip : ∀ j, ∃ τ : Y → Y, MeasurePreserving τ ν ν ∧ (∀ y, w (τ y) = w y) ∧ (∀ y i, i ≠ j → N (τ y) i = N y i) ∧ ∀ y, N (τ y) j = -N y j

/-- The part of a combination known before step `j`. -/
def head (v : ℕ → Ev r) (j : ℕ) (x : ℕ → ℝ) : Ev r := ∑ k ∈ Finset.range j, x k • v k

section dice
variable (ψ : ℕ → Ev r → Ev r) (v z c : ℕ → Ev r) (s : ℕ → ℝ) (w : Y → Ev r) (N : Y → ℕ → ℝ)

/-- What earlier variables have already predicted. -/
def told : ℕ → Y → (ℕ → ℝ) → Ev r
  | 0, _, _ => 0
  | j + 1, y, x => told j y x + (⟪c j, ψ j (head v j x) + w y - told j y x⟫ + s j * N y j) • z j

/-- The variable of step `j`. -/
def die (j : ℕ) (y : Y) (x : ℕ → ℝ) : ℝ := ⟪c j, ψ j (head v j x) + w y - told ψ v z c s w N j y x⟫ + s j * N y j

theorem told_succ (j : ℕ) (y : Y) (x : ℕ → ℝ) : told ψ v z c s w N (j + 1) y x = told ψ v z c s w N j y x + die ψ v z c s w N j y x • z j := rfl

theorem told_sum (j : ℕ) (y : Y) (x : ℕ → ℝ) : told ψ v z c s w N j y x = ∑ i ∈ Finset.range j, die ψ v z c s w N i y x • z i := by
  induction j with
  | zero => simp [told]
  | succ j ih => rw [told_succ, Finset.sum_range_succ, ih]

theorem head_congr {j : ℕ} {x x' : ℕ → ℝ} (h : ∀ i < j, x i = x' i) : head v j x = head v j x' :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem told_congr {j : ℕ} {x x' : ℕ → ℝ} {y y' : Y} (hw : w y = w y') (h : ∀ i < j, x i = x' i) (h' : ∀ i < j, N y i = N y' i) : told ψ v z c s w N j y x = told ψ v z c s w N j y' x' := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [told]
    rw [ih (fun i hi => h i (by omega)) (fun i hi => h' i (by omega)), hw, h' j (Nat.lt_succ_self j), head_congr v fun i hi => h i (Nat.lt_succ_of_lt hi)]

theorem die_congr {j : ℕ} {x x' : ℕ → ℝ} {y y' : Y} (hw : w y = w y') (h : ∀ i < j, x i = x' i) (h' : ∀ i < j + 1, N y i = N y' i) : die ψ v z c s w N j y x = die ψ v z c s w N j y' x' := by
  unfold die
  rw [told_congr ψ v z c s w N hw h fun i hi => h' i (by omega), hw, h' j (Nat.lt_succ_self j), head_congr v h]

variable {ψ w N}

/-- Bounded measurable functions. -/
def Nice {Z : Type*} [MeasurableSpace Z] (f : Z → ℝ) : Prop := Measurable f ∧ ∃ M, ∀ q, |f q| ≤ M

namespace Nice
variable {Z : Type*} [MeasurableSpace Z] {f g : Z → ℝ}
theorem add (hf : Nice f) (hg : Nice g) : Nice fun q => f q + g q := by
  obtain ⟨a, M, hM⟩ := hf; obtain ⟨b, M', hM'⟩ := hg
  exact ⟨a.add b, M + M', fun q => (abs_add_le _ _).trans (add_le_add (hM q) (hM' q))⟩
theorem mul (hf : Nice f) (hg : Nice g) : Nice fun q => f q * g q := by
  obtain ⟨a, M, hM⟩ := hf; obtain ⟨b, M', hM'⟩ := hg
  exact ⟨a.mul b, M * M', fun q => by rw [abs_mul]; exact mul_le_mul (hM q) (hM' q) (abs_nonneg _) ((abs_nonneg _).trans (hM q))⟩
theorem const (a : ℝ) : Nice fun _ : Z => a := ⟨measurable_const, |a|, fun _ => le_rfl⟩
theorem neg (hf : Nice f) : Nice fun q => -f q := by simpa using (const (-1)).mul hf
theorem sub (hf : Nice f) (hg : Nice g) : Nice fun q => f q - g q := by simpa [sub_eq_add_neg] using hf.add hg.neg
theorem sum {ι : Type*} (I : Finset ι) {f : ι → Z → ℝ} (h : ∀ i ∈ I, Nice (f i)) : Nice fun q => ∑ i ∈ I, f i q := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using const (Z := Z) 0
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem int (hf : Nice f) (μ : Measure Z) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨a, M, hM⟩ := hf
  exact Integrable.of_bound a.aestronglyMeasurable M (Eventually.of_forall hM)
theorem comp {Z' : Type*} [MeasurableSpace Z'] (hf : Nice f) {φ : Z' → Z} (hφ : Measurable φ) : Nice fun q => f (φ q) := ⟨hf.1.comp hφ, hf.2.imp fun _ h _ => h _⟩
end Nice

variable {ν : Measure Y} {L : Mt r} {B : ℝ}

theorem pick_measurable (k : ℕ) : Measurable fun x : Fin p → ℝ => pick x k := by
  unfold pick; split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

theorem head_meas (j : ℕ) : Measurable fun x : Fin p → ℝ => head v j (pick x) := pick_meas v _

theorem die_nice (hw : Seeds ν w N L B) (hψ : ∀ j, Measurable (ψ j)) (bψ : ∀ j x, ‖ψ j x‖ ≤ 1) (j : ℕ) :
    Nice (fun q : Y × (Fin p → ℝ) => die ψ v z c s w N j q.1 (pick q.2)) ∧ ∀ a : Ev r, Nice fun q : Y × (Fin p → ℝ) => ⟪a, told ψ v z c s w N j q.1 (pick q.2)⟫ := by
  have n1 (j) (a : Ev r) : Nice fun q : Y × (Fin p → ℝ) => ⟪a, ψ j (head v j (pick q.2))⟫ := ⟨measurable_const.inner ((hψ j).comp ((head_meas v j).comp measurable_snd)), ‖a‖, fun _ =>
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (bψ j _))⟩
  have n2 (a : Ev r) : Nice fun q : Y × (Fin p → ℝ) => ⟪a, w q.1⟫ := ⟨measurable_const.inner (hw.mw.comp measurable_fst), ‖a‖ * B, fun _ =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw.bw _) (norm_nonneg _))⟩
  have n3 (j) : Nice fun q : Y × (Fin p → ℝ) => N q.1 j := ⟨(hw.mN j).comp measurable_fst, 1, fun q => by
    have := hw.sN q.1 j
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (N q.1 j)]⟩
  have step (j) (h : ∀ a : Ev r, Nice fun q : Y × (Fin p → ℝ) => ⟪a, told ψ v z c s w N j q.1 (pick q.2)⟫) : Nice (fun q : Y × (Fin p → ℝ) => die ψ v z c s w N j q.1 (pick q.2)) := by
    unfold die
    simp only [inner_sub_right, inner_add_right]
    exact (((n1 j _).add (n2 _)).sub (h _)).add ((Nice.const _).mul (n3 j))
  have all : ∀ a : Ev r, Nice fun q : Y × (Fin p → ℝ) => ⟪a, told ψ v z c s w N j q.1 (pick q.2)⟫ := by
    induction j with
    | zero => intro a; simp only [told, inner_zero_right]; exact Nice.const 0
    | succ j ih =>
      intro a
      simp only [told_succ, inner_add_right, inner_smul_right]
      exact (ih a).add ((step j ih).mul (Nice.const _))
  exact ⟨step j all, all⟩
end dice

/-- Take the first coordinates from one vector and the others from another one. -/
def braid (j : ℕ) (q : (Fin p → ℝ) × (Fin p → ℝ)) (i : Fin p) : ℝ := if i.1 < j then q.1 i else q.2 i

theorem braid_law (j : ℕ) : MeasurePreserving (braid (p := p) j) ((gauss (Fin p)).prod (gauss (Fin p))) (gauss (Fin p)) := by
  have m : Measurable (braid (p := p) j) := measurable_pi_iff.mpr fun i => by
    unfold braid; split_ifs
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨m, ?_⟩
  symm
  refine Measure.pi_eq fun S hS => ?_
  rw [Measure.map_apply m (MeasurableSet.univ_pi hS)]
  have e1 : braid (p := p) j ⁻¹' (univ.pi S) = (univ.pi fun i => if i.1 < j then S i else univ) ×ˢ (univ.pi fun i => if i.1 < j then univ else S i) := by
    ext q
    simp only [mem_preimage, mem_univ_pi, mem_prod, braid]
    constructor
    · refine fun h => ⟨fun i => ?_, fun i => ?_⟩ <;> have := h i <;> split_ifs at this ⊢ <;> simp_all
    · intro h i
      have a := h.1 i; have b := h.2 i
      split_ifs at a b ⊢ <;> assumption
  rw [e1, Measure.prod_prod]
  unfold Projection.Gibbs.gauss
  rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **Predicting the winner**: against functions of the first coordinates it can be replaced by its conditional mean. -/
theorem foresee (h : Simplex r e) {v : ℕ → Ev r} (hv : gram v (Finset.range p) = 1) {j : ℕ} (hj : j ≤ p) {f : (Fin p → ℝ) → ℝ} (hf : Nice f) (dep : ∀ x x' : Fin p → ℝ, (∀ i : Fin p, i.1 < j → x i = x' i) → f x = f x') (a : Ev r) :
    ∫ x, f x * ⟪a, win e (head v p (pick x))⟫ ∂gauss (Fin p) = ∫ x, f x * ⟪a, look e (gram v (Finset.range j)) (head v j (pick x))⟫ ∂gauss (Fin p) := by
  have nw : Nice fun x : Fin p → ℝ => f x * ⟪a, win e (head v p (pick x))⟫ := hf.mul ⟨measurable_const.inner (win_meas.comp (head_meas v p)), ‖a‖, fun x => ballot_le h a _⟩
  rw [← (braid_law j).map_eq, integral_map (braid_law j).measurable.aemeasurable nw.1.aestronglyMeasurable, integral_prod _ ((nw.comp (braid_law j).measurable).int _), (braid_law j).map_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e1 (x' : Fin p → ℝ) : f (braid j (x, x')) = f x := dep _ _ fun i hi => by simp [braid, hi]
  have e2 (x' : Fin p → ℝ) : head v p (pick (braid j (x, x'))) = ∑ k ∈ Finset.range j, pick x k • v k + ∑ k ∈ Finset.Ico j p, pick x' k • v k := by
    unfold head
    rw [← Finset.sum_range_add_sum_Ico _ hj]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp hk
      simp [pick, braid, this, this.trans_le hj]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_Ico.mp hk
      simp [pick, braid, this.2, not_lt.mpr this.1]
  simp only [e1, e2]
  rw [integral_const_mul]
  congr 1
  have i1 : Integrable (fun x' : Fin p → ℝ => win e (∑ k ∈ Finset.range j, pick x k • v k + ∑ k ∈ Finset.Ico j p, pick x' k • v k)) (gauss (Fin p)) :=
    Integrable.of_bound (win_meas.comp (measurable_const.add (pick_meas v _))).aestronglyMeasurable 1 (Eventually.of_forall fun _ => (win_norm h _).le)
  rw [integral_inner i1]
  exact congrArg (fun t => ⟪a, t⟫) (glance_look hv hj x)
end GaussianCenters
