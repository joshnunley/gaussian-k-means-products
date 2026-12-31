import FiveCrown
import FiveSteer
/-! **The winning vertex**, a Lipschitz approximation, and the matrix `C(R)`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- Vertex `i` is the first one with the largest product. -/
def First (e : Fin (r + 1) → Ev r) (i : Fin (r + 1)) (x : Ev r) : Prop := (∀ j, ⟪e j, x⟫ ≤ ⟪e i, x⟫) ∧ ∀ j < i, ⟪e j, x⟫ < ⟪e i, x⟫

theorem first_meas (i : Fin (r + 1)) : MeasurableSet {x | First e i x} := by
  unfold First
  simp only [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) (by fun_prop)).inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) (by fun_prop))

theorem first_exists (x : Ev r) : ∃ i, First e i x := by
  classical
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪e j, x⟫) ⟨0, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun i => ∀ j, ⟪e j, x⟫ ≤ ⟪e i, x⟫
  have ne : S.Nonempty := ⟨m, by simpa [S] using fun j => hm j (Finset.mem_univ _)⟩
  have h1 : ∀ j, ⟪e j, x⟫ ≤ ⟪e (S.min' ne), x⟫ := by have := S.min'_mem ne; simpa [S] using this
  refine ⟨S.min' ne, h1, fun j hj => lt_of_le_of_ne (h1 j) fun q => ?_⟩
  have : j ∈ S := by simpa [S] using fun k => (h1 k).trans_eq q.symm
  exact absurd (S.min'_le j this) (not_le.mpr hj)

theorem first_unique {x : Ev r} {i j : Fin (r + 1)} (hi : First e i x) (hj : First e j x) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2 i h) (not_lt.mpr (hi.1 j))
  · exact h
  · exact absurd (hi.2 j h) (not_lt.mpr (hj.1 i))

/-- The winning vertex, the first one at ties. -/
def win (e : Fin (r + 1) → Ev r) (x : Ev r) : Ev r := ∑ i, {x | First e i x}.indicator (fun _ => e i) x

theorem win_first {x : Ev r} {i : Fin (r + 1)} (h : First e i x) : win e x = e i := by
  unfold win
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem (s := {x | First e i x}) h fun _ => e i
  · intro j _ hj; exact indicator_of_notMem (s := {x | First e j x}) (fun k => hj (first_unique k h)) fun _ => e j
  · exact fun k => absurd (Finset.mem_univ i) k

theorem win_meas : Measurable (win e) := Finset.measurable_sum _ fun i _ => measurable_const.indicator (first_meas i)

theorem win_norm (h : Simplex r e) (x : Ev r) : ‖win e x‖ = 1 := by
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  rw [win_first hi, h.norm]

theorem win_le (x : Ev r) (j : Fin (r + 1)) : ⟪e j, x⟫ ≤ ⟪win e x, x⟫ := by
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  rw [win_first hi]; exact hi.1 j

theorem win_top (x : Ev r) : ⟪win e x, x⟫ = top e x := by
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  rw [win_first hi]
  exact le_antisymm (le_top e x i) (top_le hi.1)

theorem win_cross (x y : Ev r) : ⟪win e y, x⟫ ≤ top e x := by
  obtain ⟨i, hi⟩ := first_exists (e := e) y
  rw [win_first hi, ← win_top]
  exact win_le x i

/-- The gradient inequality in both directions. -/
theorem top_step (x h : Ev r) : 0 ≤ ⟪win e (x + h), h⟫ - (top e (x + h) - top e x) ∧ ⟪win e (x + h), h⟫ - (top e (x + h) - top e x) ≤ ⟪win e (x + h) - win e x, h⟫ := by
  have a := win_top (e := e) (x + h)
  have b := win_top (e := e) x
  have c := win_cross (e := e) x (x + h)
  have k := win_cross (e := e) (x + h) x
  rw [inner_add_right] at a k
  rw [inner_sub_left]
  constructor <;> linarith

/-- The largest product with another vertex. -/
def foil (e : Fin (r + 1) → Ev r) (i : Fin (r + 1)) (hi : (Finset.univ.erase i).Nonempty) (x : Ev r) : ℝ := (Finset.univ.erase i).sup' hi fun j => ⟪e j, x⟫

theorem others (h : Simplex r e) (i : Fin (r + 1)) : (Finset.univ.erase i).Nonempty := by
  have := h.pos
  rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega

/-- The lead of vertex `i`. -/
def lead (h : Simplex r e) (i : Fin (r + 1)) (x : Ev r) : ℝ := ⟪e i, x⟫ - foil e i (others h i) x

theorem foil_lip (h : Simplex r e) (i : Fin (r + 1)) (x y : Ev r) : foil e i (others h i) x ≤ foil e i (others h i) y + ‖x - y‖ := by
  refine Finset.sup'_le _ _ fun j hj => ?_
  have a : ⟪e j, y⟫ ≤ foil e i (others h i) y := Finset.le_sup' (fun j => ⟪e j, y⟫) hj
  have b := real_inner_le_norm (e j) (x - y)
  rw [h.norm, inner_sub_right] at b
  linarith

theorem lead_lip (h : Simplex r e) (i : Fin (r + 1)) (x y : Ev r) : |lead h i x - lead h i y| ≤ 2 * ‖x - y‖ := by
  have a := abs_real_inner_le_norm (e i) (x - y)
  rw [h.norm, inner_sub_right, abs_le] at a
  have b := foil_lip h i x y
  have c := foil_lip h i y x
  rw [norm_sub_rev] at c
  unfold lead
  rw [abs_le]; constructor <;> linarith [a.1, a.2]

theorem lead_other (h : Simplex r e) {i : Fin (r + 1)} {x : Ev r} (hi : First e i x) {j : Fin (r + 1)} (hj : j ≠ i) : lead h j x ≤ 0 := by
  have : ⟪e i, x⟫ ≤ foil e j (others h j) x := Finset.le_sup' (fun k => ⟪e k, x⟫) (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩)
  have := hi.1 j
  unfold lead; linarith

theorem lead_pos (h : Simplex r e) {i : Fin (r + 1)} {x : Ev r} (hi : ∀ j ≠ i, ⟪e j, x⟫ < ⟪e i, x⟫) : 0 < lead h i x := by
  unfold lead foil
  rw [sub_pos, Finset.sup'_lt_iff]
  exact fun j hj => hi j (Finset.ne_of_mem_erase hj)

/-- A ramp in the lead. -/
def edge (h : Simplex r e) (τ : ℝ) (i : Fin (r + 1)) (x : Ev r) : ℝ := min 1 (max 0 (lead h i x / τ))

theorem edge_mem (h : Simplex r e) (τ : ℝ) (i : Fin (r + 1)) (x : Ev r) : edge h τ i x ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem edge_lip (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) (i : Fin (r + 1)) (x y : Ev r) : |edge h τ i x - edge h τ i y| ≤ 2 / τ * ‖x - y‖ := by
  have a : |edge h τ i x - edge h τ i y| ≤ |lead h i x / τ - lead h i y / τ| := by
    unfold edge
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    refine max_le (abs_nonneg _) ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero]
    exact max_le (abs_nonneg _) le_rfl
  refine a.trans ?_
  rw [← sub_div, abs_div, abs_of_pos hτ, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (lead_lip h i x y) hτ.le

theorem edge_other (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) {i : Fin (r + 1)} {x : Ev r} (hi : First e i x) {j : Fin (r + 1)} (hj : j ≠ i) : edge h τ j x = 0 := by
  unfold edge
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (lead_other h hi hj) hτ.le), min_eq_right zero_le_one]

/-- The Lipschitz approximation of the winning vertex. -/
def soft (h : Simplex r e) (τ : ℝ) (x : Ev r) : Ev r := ∑ i, edge h τ i x • e i

/-- The size of the error. -/
def blur (h : Simplex r e) (τ : ℝ) (x : Ev r) : ℝ := 1 - ∑ i, edge h τ i x

theorem edge_sum (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) {i : Fin (r + 1)} {x : Ev r} (hi : First e i x) : ∑ j, edge h τ j x = edge h τ i x := by
  rw [Finset.sum_eq_single i]
  · intro j _ hj; exact edge_other h hτ hi hj
  · exact fun k => absurd (Finset.mem_univ i) k

theorem blur_mem (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) (x : Ev r) : blur h τ x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  have := edge_mem h τ i x
  unfold blur
  rw [edge_sum h hτ hi]
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem soft_near (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) (x : Ev r) : ‖win e x - soft h τ x‖ = blur h τ x := by
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  have b := blur_mem h hτ x
  unfold blur at b ⊢
  rw [edge_sum h hτ hi] at b ⊢
  have s : soft h τ x = edge h τ i x • e i := by
    unfold soft
    rw [Finset.sum_eq_single i]
    · intro j _ hj; rw [edge_other h hτ hi hj, zero_smul]
    · exact fun k => absurd (Finset.mem_univ i) k
  rw [s, win_first hi, ← one_smul ℝ (e i), smul_smul, mul_one, ← sub_smul, norm_smul, h.norm, mul_one, Real.norm_of_nonneg b.1]

theorem soft_norm (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) (x : Ev r) : ‖soft h τ x‖ ≤ 1 := by
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  have s : soft h τ x = edge h τ i x • e i := by
    unfold soft
    rw [Finset.sum_eq_single i]
    · intro j _ hj; rw [edge_other h hτ hi hj, zero_smul]
    · exact fun k => absurd (Finset.mem_univ i) k
  have := edge_mem h τ i x
  rw [s, norm_smul, h.norm, mul_one, Real.norm_of_nonneg this.1]; exact this.2

theorem soft_lip (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) (x y : Ev r) : ‖soft h τ x - soft h τ y‖ ≤ (r + 1) * (2 / τ) * ‖x - y‖ := by
  unfold soft
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl) (b := ∑ _i : Fin (r + 1), 2 / τ * ‖x - y‖))
  rw [← sub_smul, norm_smul, h.norm, mul_one]
  exact edge_lip h hτ i x y

theorem blur_lip (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) (x y : Ev r) : |blur h τ x - blur h τ y| ≤ (r + 1) * (2 / τ) * ‖x - y‖ := by
  have e1 : blur h τ x - blur h τ y = ∑ i, (edge h τ i y - edge h τ i x) := by unfold blur; rw [Finset.sum_sub_distrib]; ring
  rw [e1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl) (b := ∑ _i : Fin (r + 1), 2 / τ * ‖x - y‖))
  rw [abs_sub_comm]
  exact edge_lip h hτ i x y

/-- A Gaussian vector is almost surely not orthogonal to a fixed nonzero vector. -/
theorem ray_null {x : Ev r} (hx : x ≠ 0) : ∀ᵐ g ∂gau (1 : Mt r), ⟪x, g⟫ ≠ 0 := by
  have l : (gau (1 : Mt r)).map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖₊ ^ 2) := by
    have g1 : gau (1 : Mt r) = stdGaussian (Ev r) := multivariateGaussian_zero_one
    change (gau (1 : Mt r)).map (InnerProductSpace.toDual ℝ (Ev r) x) = _
    rw [g1, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    congr 1
    ext; simp
  have na : NullSingletonClass (gaussianReal 0 (‖x‖₊ ^ 2)) := nullSingletonClass_gaussianReal (by simpa using hx)
  have a : gaussianReal 0 (‖x‖₊ ^ 2) {0} = 0 := measure_singleton _
  rw [← l, Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at a
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact a

theorem win_unique (h : Simplex r e) : ∀ᵐ x ∂gau (1 : Mt r), ∃ i, First e i x ∧ 0 < lead h i x := by
  have a : ∀ᵐ x ∂gau (1 : Mt r), ∀ i j, i ≠ j → ⟪e i - e j, x⟫ ≠ 0 := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases c : i = j
    · exact Eventually.of_forall fun _ n => absurd c n
    · have : e i - e j ≠ 0 := by
        intro z
        have g := h.gap c
        rw [z] at g
        have := h.pos
        have : (0:ℝ) < 2 * (r + 1) / r := by have : (0:ℝ) < r := Nat.cast_pos.mpr this; positivity
        simp at g; linarith
      filter_upwards [ray_null this] with x hx _ using hx
  filter_upwards [a] with x hx
  obtain ⟨i, hi⟩ := first_exists (e := e) x
  refine ⟨i, hi, lead_pos h fun j hj => lt_of_le_of_ne (hi.1 j) fun q => hx j i hj ?_⟩
  rw [inner_sub_left, q, sub_self]

theorem blur_cont (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) : Continuous (blur h τ) := by
  have : Lip ((r + 1) * (2 / τ)) (blur h τ) := fun x y => by linarith [(abs_le.mp (blur_lip h hτ x y)).2]
  exact this.cont

/-- **The approximation error vanishes.** -/
theorem blur_small (h : Simplex r e) {ε : ℝ} (hε : 0 < ε) : ∃ τ > 0, ∫ x, blur h τ x ∂gau (1 : Mt r) ≤ ε := by
  have lim : Tendsto (fun m : ℕ => ∫ x, blur h (1 / ((m:ℝ) + 1)) x ∂gau (1 : Mt r)) atTop (𝓝 (∫ _, (0:ℝ) ∂gau (1 : Mt r))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => (blur_cont h (by positivity)).aestronglyMeasurable) (integrable_const _) (fun m => Eventually.of_forall fun x => ?_) ?_
    · have := blur_mem h (τ := 1 / ((m:ℝ) + 1)) (by positivity) x
      rw [Real.norm_of_nonneg this.1]; exact this.2
    · filter_upwards [win_unique h] with x hx
      obtain ⟨i, hi, p⟩ := hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / lead h i x)
      filter_upwards [eventually_ge_atTop M] with m hm
      have t : (0:ℝ) < 1 / ((m:ℝ) + 1) := by positivity
      unfold blur
      rw [edge_sum h t hi]
      have : 1 ≤ lead h i x / (1 / ((m:ℝ) + 1)) := by
        rw [div_div_eq_mul_div, div_one]
        have k : 1 / lead h i x < (m:ℝ) + 1 := hM.trans_le ((Nat.cast_le.mpr hm).trans (by linarith))
        rw [div_lt_iff₀ p] at k; linarith
      rw [edge, max_eq_right (by linarith), min_eq_left this, sub_self]
  rw [integral_zero] at lim
  obtain ⟨m, hm⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  exact ⟨_, by positivity, hm.le⟩
end GaussianCenters
#print axioms GaussianCenters.blur_small
