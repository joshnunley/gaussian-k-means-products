import FiveSolid
import FiveOracle
/-! **Proposition 5, the first two assertions**: the score of a frame returned after few products is the value of a feasible list. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gmat fill State Frame0 nrm measurable_nrm measurable_mvec measurable_mtrans measurable_msub measurable_entry)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r} {Ω : Type*} [MeasurableSpace Ω]

theorem faithful_short {N p : ℕ} (hp : p ≤ N) {B B' : ℕ → Fin n → ℝ} {y y' : Fin n → Ev r} {v v' : ℕ → Ev r} {s ε : ℝ} (hy : ∀ l, y l = y' l) (hv : ∀ k < N, v k = v' k) (hB : ∀ k < N, B k = B' k)
    (z : ∀ k < N, p ≤ k → v k = 0) (f : Faithful e d N B y v s ε) : Faithful e d p B' y' v' s ε := by
  obtain rfl : y = y' := funext hy
  have t (k) (hk : k < N) : tie e B y k = tie e B' y k := by unfold tie; rw [hB k hk]
  have g (u u' : ℕ → Ev r) (M : ℕ) (hu : ∀ k < M, u k = u' k) : gram u (Finset.range M) = gram u' (Finset.range M) := gram_congr fun k hk => hu k (Finset.mem_range.mp hk)
  obtain ⟨a, b, c⟩ := f
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · have : tale N v (tie e B y) = tale p v' (tie e B' y) := by
      unfold tale
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr hp) fun k hk hk' => by
        rw [z k (Finset.mem_range.mp hk) (not_lt.mp fun l => hk' (Finset.mem_range.mpr l)), inner_zero_left]]
      exact Finset.sum_congr rfl fun k hk => by
        have := (Finset.mem_range.mp hk).trans_le hp
        rw [hv k this, t k this]
    rwa [← this]
  · rw [← b, ← g v v' p fun k hk => hv k (hk.trans_le hp)]
    unfold gram
    refine Finset.sum_subset (Finset.range_subset_range.mpr hp) fun k hk hk' => ?_
    rw [z k (Finset.mem_range.mp hk) (not_lt.mp fun l => hk' (Finset.mem_range.mpr l))]
    ext i j; simp [vecMulVec]
  · have := c j (hj.trans_le hp)
    rwa [g v v' j fun k hk => hv k (hk.trans (hj.trans_le hp)), g _ _ (j + 1) fun k hk => t k (by omega)] at this

namespace Procedure
variable (P : Procedure Ω n d (Matrix (Fin d) (Fin r) ℝ)) (T : ℕ)

/-- The left directions met by the procedure on data `X`. -/
def lefts (p : Ω × Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : Fin n → ℝ := Expose.left' (P.machine T p.1) p.2 k

/-- The rows of the data in the returned frame. -/
def image (p : Ω × Matrix (Fin n) (Fin d) ℝ) (l : Fin n) : Ev r := toLp 2 ((P.result T p.1 p.2)ᵀ *ᵥ p.2 l)

/-- The rows `v` of the list. -/
def vees (p : Ω × Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : Ev r := toLp 2 ((P.result T p.1 p.2)ᵀ *ᵥ Expose.right' (P.machine T p.1) p.2 k)

/-- The pairings `z` of the list. -/
def zees (e : Fin (r + 1) → Ev r) (p : Ω × Matrix (Fin n) (Fin d) ℝ) (k : ℕ) : Ev r := tie e (P.lefts T p) (P.image T p) k

/-- The score of the returned frame. -/
def frameval (e : Fin (r + 1) → Ev r) (p : Ω × Matrix (Fin n) (Fin d) ℝ) : ℝ := (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (P.image T p l) - mean (top e))

theorem ask_y {s : Ω × Matrix (Fin n) (Fin d) ℝ → State (Fin n) (Fin d)} (hs : Measurable s) (k : ℕ) : Measurable fun p => (P.machine T p.1 k).y (s p) := by
  unfold machine
  by_cases h : k < T
  · simp only [h, if_true]
    exact ((P.ask_meas k).comp (measurable_fst.prodMk (P.replies_meas k measurable_fst hs.snd.snd))).snd
  · simp only [h, if_false]; exact measurable_const

theorem ask_x {s : Ω × Matrix (Fin n) (Fin d) ℝ → State (Fin n) (Fin d)} (hs : Measurable s) (k : ℕ) : Measurable fun p => (P.machine T p.1 k).x (s p) := by
  unfold machine
  by_cases h : k < T
  · simp only [h, if_true]
    exact ((P.ask_meas k).comp (measurable_fst.prodMk (P.replies_meas k measurable_fst hs.snd.snd))).fst
  · simp only [h, if_false]
    by_cases h' : k - T < r
    · simp only [h', dif_pos]
      refine measurable_pi_iff.2 fun a => ?_
      exact measurable_entry (P.result_meas T measurable_fst hs.snd.snd) _ _
    · simp only [h', dif_neg, not_false_eq_true]; exact measurable_const

theorem pull_left {s : Ω × Matrix (Fin n) (Fin d) ℝ → State (Fin n) (Fin d)} (hs : Measurable s) (k : ℕ) : Measurable fun p => (P.machine T p.1 k).left (s p) := by
  unfold Expose.Query.left
  exact measurable_nrm.comp (measurable_mvec (measurable_msub measurable_const hs.fst) (P.ask_y T hs k))

theorem pull_right {s : Ω × Matrix (Fin n) (Fin d) ℝ → State (Fin n) (Fin d)} (hs : Measurable s) (k : ℕ) {z : Ω × Matrix (Fin n) (Fin d) ℝ → Fin d → ℝ} (hz : Measurable z) : Measurable fun p => (P.machine T p.1 k).right (s p) (z p) := by
  unfold Expose.Query.right
  exact measurable_nrm.comp (measurable_mvec (measurable_msub measurable_const hs.snd.fst) (hz.add (P.ask_x T hs k)))

theorem state_meas (k : ℕ) : Measurable fun p : Ω × Matrix (Fin n) (Fin d) ℝ => Expose.run (P.machine T p.1) p.2 k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [Expose.run]
    unfold Expose.Query.ask
    have l := P.pull_left T ih k
    have z : Measurable fun p : Ω × Matrix (Fin n) (Fin d) ℝ => p.2ᵀ *ᵥ (P.machine T p.1 k).left (Expose.run (P.machine T p.1) p.2 k) := measurable_mvec (measurable_mtrans measurable_snd) l
    have v := P.pull_right T ih k z
    exact Access.Exposure.measurable_putR (Access.Exposure.measurable_putL ih l z) v (measurable_mvec measurable_snd v)

theorem lefts_meas (k : ℕ) : Measurable fun p : Ω × Matrix (Fin n) (Fin d) ℝ => P.lefts T p k := P.pull_left T (P.state_meas T k) k

theorem rights_meas (k : ℕ) : Measurable fun p : Ω × Matrix (Fin n) (Fin d) ℝ => Expose.right' (P.machine T p.1) p.2 k :=
  P.pull_right T (P.state_meas T k) k (measurable_mvec (measurable_mtrans measurable_snd) (P.lefts_meas T k))

theorem image_meas (l : Fin n) : Measurable fun p => P.image T p l :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_mvec (measurable_mtrans (P.result_meas T measurable_fst measurable_snd)) ((measurable_pi_apply l).comp measurable_snd))

theorem vees_meas (k : ℕ) : Measurable fun p => P.vees T p k :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_mvec (measurable_mtrans (P.result_meas T measurable_fst measurable_snd)) (P.rights_meas T k))

theorem zees_meas (k : ℕ) : Measurable fun p => P.zees T e p k := by
  unfold zees tie
  exact (Finset.measurable_sum _ fun l _ => ((measurable_pi_apply l).comp (P.lefts_meas T k)).smul (win_meas.comp (P.image_meas T l))).const_smul (√(n:ℝ))⁻¹

theorem frameval_meas : Measurable (P.frameval T e) := by
  have : Continuous (top e) := by
    unfold top
    exact Continuous.finset_sup'_apply _ fun i _ => by fun_prop
  exact (Finset.measurable_sum _ fun l _ => (this.measurable.comp (P.image_meas T l)).sub_const _).const_mul _

/-- The list reproduces the score up to `s` and is feasible at slack `ε`. -/
def Sound (e : Fin (r + 1) → Ev r) (s ε : ℝ) (p : Ω × Matrix (Fin n) (Fin d) ℝ) : Prop :=
  |P.frameval T e p - tale (T + r) (P.vees T p) (P.zees T e p)| ≤ s ∧ Feasible e (T + r) (ε • 1) (P.vees T p) (P.zees T e p)

theorem sound_meas (s ε : ℝ) : MeasurableSet {p | P.Sound T e s ε p} := by
  refine MeasurableSet.inter ?_ (feasible_meas (P.vees_meas T) (P.zees_meas T))
  refine measurableSet_le ((P.frameval_meas T).sub (Finset.measurable_sum _ fun k _ => ?_)).abs measurable_const
  exact (P.vees_meas T k).inner (P.zees_meas T k)

variable (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

/-- **Transfer** from the exposure to the data. -/
theorem sound_fill {N : ℕ} (hN : T + r ≤ N) (X : Matrix (Fin n) (Fin d) ℝ) (hQ : ∀ X, (P.result T ω X)ᵀ * P.result T ω X = 1) {s ε : ℝ}
    (f : ∀ v : ℕ → Ev r, gram v (Finset.range N) = 1 → (∀ i, Expose.rgt (P.machine T ω) ξ i = 0 → v i = 0) → Faithful e d N (Expose.lft (P.machine T ω) ξ) (rows (P.machine T ω) ξ N v) v s ε) :
    P.Sound T e s ε (ω, fill (Expose.sim (P.machine T ω) ξ N) X) := by
  set q := P.machine T ω with hq
  set M := fill (Expose.sim q ξ N) X with hM
  set Q := P.result T ω M with hQd
  have q1 : Qᵀ * Q = 1 := hQ M
  have e1 : Q = P.result T ω (Expose.sim q ξ (T + r)).2.2 := P.result_persist T ω ξ (Nat.le_add_right T r) (Expose.fits_fill q ξ hN X)
  have e2 : (Expose.sim q ξ (T + r)).2.1 * Q = Q := by rw [e1]; exact P.frame_known T ω ξ
  have e3 : (Expose.sim q ξ N).2.1 * Q = Q := by
    conv_lhs => rw [← e2, ← Matrix.mul_assoc, Expose.C_mul q ξ hN]
    exact e2
  let v : ℕ → Ev r := fun k => toLp 2 (Qᵀ *ᵥ Expose.rgt q ξ k)
  have v1 : gram v (Finset.range N) = 1 := by
    have k : Qᵀ * Q = Qᵀ * ((Expose.sim q ξ N).2.1 * Q) := by rw [e3]
    rw [← q1, k, Expose.sim_C, Matrix.sum_mul, Matrix.mul_sum]
    unfold gram
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [vecMulVec_mul, mul_vecMulVec, ← mulVec_transpose]
  have v2 : ∀ i, Expose.rgt q ξ i = 0 → v i = 0 := fun i hi => by simp [v, hi]
  have v3 : ∀ k < N, T + r ≤ k → v k = 0 := fun k _ hk => by
    have z : (Expose.sim q ξ (T + r)).2.1 *ᵥ Expose.rgt q ξ k = 0 := by
      rw [Expose.sim_C, sum_mulVec]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [vecMulVec_mulVec, Expose.rgt_orthogonal q ξ (((Finset.mem_range.mp hi).trans_le hk).ne)]; simp
    have : Qᵀ *ᵥ Expose.rgt q ξ k = 0 := by
      have k : Qᵀ = ((Expose.sim q ξ (T + r)).2.1 * Q)ᵀ := by rw [e2]
      rw [k, transpose_mul, (Expose.valid_sim q ξ (T + r)).symC, ← mulVec_mulVec, z, mulVec_zero]
    simp [v, this]
  have yv (l) : rows q ξ N v l = P.image T (ω, M) l := by
    have a : M * Q = ∑ k ∈ Finset.range N, vecMulVec (Expose.img q ξ k) (Qᵀ *ᵥ Expose.rgt q ξ k) := by
      have k : M * Q = M * ((Expose.sim q ξ N).2.1 * Q) := by rw [e3]
      rw [k, Expose.sim_C, Matrix.sum_mul, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [vecMulVec_mul, mul_vecMulVec, Expose.fill_right q ξ (Finset.mem_range.mp hk), ← mulVec_transpose]
    ext i
    unfold rows
    rw [sum_coord]
    have b := congrFun (congrFun a l) i
    rw [Matrix.sum_apply] at b
    change _ = (Qᵀ *ᵥ M l) i
    have c : (Qᵀ *ᵥ M l) i = (M * Q) l i := by rw [mul_apply, mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [c, b]; rfl
  exact faithful_short hN yv (fun k hk => by change _ = toLp 2 (Qᵀ *ᵥ Expose.right' q M k); rw [Expose.right_fill q ξ hk]) (fun k hk => (Expose.left_fill q ξ hk.le X).symm) v3 (f v v1 v2)

/-- The probability of a failure is at most that in the exposure. -/
theorem sound_le {N : ℕ} (hN : T + r ≤ N) (hQ : ∀ X, (P.result T ω X)ᵀ * P.result T ω X = 1) (s ε : ℝ) :
    datalaw n d {X | ¬P.Sound T e s ε (ω, X)} ≤ noise (Fin n) (Fin d) {ξ | ¬ ∀ v : ℕ → Ev r, gram v (Finset.range N) = 1 → (∀ i, Expose.rgt (P.machine T ω) ξ i = 0 → v i = 0) → Faithful e d N (Expose.lft (P.machine T ω) ξ) (rows (P.machine T ω) ξ N v) v s ε} := by
  set bad := {ξ | ¬ ∀ v : ℕ → Ev r, gram v (Finset.range N) = 1 → (∀ i, Expose.rgt (P.machine T ω) ξ i = 0 → v i = 0) → Faithful e d N (Expose.lft (P.machine T ω) ξ) (rows (P.machine T ω) ξ N v) v s ε}
  have j := congrArg (Measure.map Prod.snd) (Expose.run_joint (P.machine T ω) N)
  rw [Measure.map_map measurable_snd (by fun_prop), Measure.map_map measurable_snd (by fun_prop)] at j
  have k : datalaw n d = ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))).map fun p => fill (Expose.sim (P.machine T ω) p.1 N) p.2 := by
    refine Eq.trans ?_ j
    exact (Measure.map_id (μ := gmat (Fin n) (Fin d))).symm
  have m : MeasurableSet {X : Fin n → Fin d → ℝ | ¬P.Sound T e s ε (ω, X)} := ((P.sound_meas T s ε).compl).preimage (measurable_const.prodMk measurable_id)
  rw [k]
  refine (Measure.map_apply (μ := (noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) (f := fun p => fill (Expose.sim (P.machine T ω) p.1 N) p.2) (by fun_prop) m).le.trans ?_
  refine (measure_mono (t := bad ×ˢ univ) ?_).trans ?_
  · intro p hp
    exact ⟨fun f => (show ¬P.Sound T e s ε (ω, fill (Expose.sim (P.machine T ω) p.1 N) p.2) from hp) (P.sound_fill T ω p.1 hN p.2 hQ f), mem_univ _⟩
  rw [Measure.prod_prod, measure_univ, mul_one]
end Procedure

/-- **Few products give feasible lists.** Along any sequence of procedures which return a frame after `T` products, with `T + r ≤ δ d / 2`,
the returned score agrees up to a multiple of `√δ` with the value of a random list which is feasible at slack `ε`, with probability tending to one. -/
theorem sound_limit (h : Simplex r e) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ}
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (Matrix (Fin (d k)) (Fin r) ℝ)) (hQ : ∀ k ω X, ((P k).result (T k) ω X)ᵀ * (P k).result (T k) ω X = 1)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {δ ε : ℝ} (hδ : 0 < δ) (δ1 : δ ≤ 4) (hε : 0 < ε) (ε1 : ε ≤ 1) (hT : ∀ᶠ k in atTop, (T k + r : ℝ) ≤ δ / 2 * d k) :
    Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | ¬(P k).Sound (T k) e (slope e * √δ) ε p}) atTop (𝓝 0) := by
  have pick (k) : ∃ ω, (ρ k).prod (datalaw (n k) (d k)) {p | ¬(P k).Sound (T k) e (slope e * √δ) ε p} ≤ datalaw (n k) (d k) {X | ¬(P k).Sound (T k) e (slope e * √δ) ε (ω, X)} := by
    have m : MeasurableSet {p | ¬(P k).Sound (T k) e (slope e * √δ) ε p} := ((P k).sound_meas (T k) _ _).compl
    have a := Measure.prod_apply (μ := ρ k) (ν := datalaw (n k) (d k)) m
    have b : ∃ ω, ∫⁻ ω, datalaw (n k) (d k) (Prod.mk ω ⁻¹' {p | ¬(P k).Sound (T k) e (slope e * √δ) ε p}) ∂ρ k ≤ datalaw (n k) (d k) (Prod.mk ω ⁻¹' {p | ¬(P k).Sound (T k) e (slope e * √δ) ε p}) := exists_lintegral_le (((lintegral_mono fun _ => prob_le_one).trans_lt (by simp)).ne)
    obtain ⟨ω, hω⟩ := b
    exact ⟨ω, a.le.trans hω⟩
  choose ω hω using pick
  have g : Tendsto (fun k => ⌊δ / 2 * (d k : ℝ)⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop (by positivity))
  have lim := faithful_limit (N := fun k => T k + r + ⌊δ / 2 * (d k : ℝ)⌋₊) (fun k => (P k).machine (T k) (ω k)) h hδ δ1 hε ε1 hd (tendsto_atTop_mono (fun k => Nat.le_add_left _ _) g) hn (by
    filter_upwards [hT] with k hk
    push_cast
    linarith [Nat.floor_le (show 0 ≤ δ / 2 * (d k : ℝ) by positivity)])
  have lim' := (ENNReal.continuous_ofReal.tendsto 0).comp lim
  rw [ENNReal.ofReal_zero] at lim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim' (fun _ => zero_le) fun k => ?_
  refine ((hω k).trans ((P k).sound_le (T k) (ω k) (Nat.le_add_right _ ⌊δ / 2 * (d k : ℝ)⌋₊) (hQ k (ω k)) _ _)).trans_eq ?_
  exact (ofReal_measureReal (measure_ne_top _ _)).symm
end GaussianCenters
#print axioms GaussianCenters.sound_limit
