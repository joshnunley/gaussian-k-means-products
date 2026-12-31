import Mathlib
/-! **Centered functions with a Gaussian bound are sub-Gaussian.** -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exp_le_sq (x : ℝ) : Real.exp x ≤ x + Real.exp (x ^ 2) := by
  have a := Real.add_one_le_exp (x ^ 2)
  rcases le_or_gt |x| 1 with h | h
  · have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h)).2; linarith
  · rcases lt_abs.mp h with h | h
    · have : Real.exp x ≤ Real.exp (x ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
      linarith
    · have : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith

/-- A function with an exponential square. -/
structure Heavy (W : Ω → ℝ) (μ : Measure Ω) : Prop where
  meas : Measurable W
  pos : ∀ x, 0 ≤ W x
  int : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 8 → Integrable (fun x => Real.exp (s * W x)) μ
  le : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 8 → ∫ x, Real.exp (s * W x) ∂μ ≤ Real.exp (6 * s)

/-- **Domination.** -/
theorem sub_of_heavy {W g : Ω → ℝ} (h : Heavy W μ) (mg : Measurable g) (cen : ∫ x, g x ∂μ = 0) {κ : ℝ} (hg : ∀ x, g x ^ 2 ≤ κ ^ 2 * W x) :
    HasSubgaussianMGF g (16 * κ ^ 2).toNNReal μ := by
  -- a bound for large times
  have big (t : ℝ) (x : Ω) : Real.exp (t * g x) ≤ Real.exp (2 * (t ^ 2 * κ ^ 2)) * Real.exp (1 / 8 * W x) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have w := h.pos x
    have q : (t * g x) ^ 2 ≤ (2 * (t ^ 2 * κ ^ 2) + 1 / 8 * W x) ^ 2 := by
      have a : (t * g x) ^ 2 ≤ t ^ 2 * κ ^ 2 * W x := by
        rw [mul_pow, mul_assoc]; exact mul_le_mul_of_nonneg_left (hg x) (sq_nonneg t)
      nlinarith [sq_nonneg (2 * (t ^ 2 * κ ^ 2) - 1 / 8 * W x)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq q (by positivity))
  have i8 := h.int (1 / 8) (by norm_num) le_rfl
  have ie (t : ℝ) : Integrable (fun x => Real.exp (t * g x)) μ :=
    (i8.const_mul (Real.exp (2 * (t ^ 2 * κ ^ 2)))).mono' (mg.const_mul t).exp.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact big t x)
  have ig : Integrable g μ := by
    refine ((ie 1).add (ie (-1))).mono' mg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, one_mul, neg_one_mul, Real.norm_eq_abs]
    rcases abs_cases (g x) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · linarith [Real.add_one_le_exp (g x), Real.exp_pos (-g x)]
    · linarith [Real.add_one_le_exp (-g x), Real.exp_pos (g x)]
  refine ⟨ie, fun t => ?_⟩
  have n : (((16 * κ ^ 2).toNNReal : ℝ≥0) : ℝ) = 16 * κ ^ 2 := Real.coe_toNNReal _ (by positivity)
  rw [n, mgf, show 16 * κ ^ 2 * t ^ 2 / 2 = 8 * (t ^ 2 * κ ^ 2) by ring]
  set s := t ^ 2 * κ ^ 2 with hs
  have s0 : 0 ≤ s := by positivity
  rcases le_or_gt s (1 / 8) with c | c
  · have m := integral_mono (ie t) ((ig.const_mul t).add (h.int s s0 c)) fun x => by
      refine (exp_le_sq (t * g x)).trans (add_le_add le_rfl (Real.exp_le_exp.mpr ?_))
      rw [mul_pow, hs, mul_assoc]; exact mul_le_mul_of_nonneg_left (hg x) (sq_nonneg t)
    simp only [Pi.add_apply] at m
    rw [integral_add (ig.const_mul t) (h.int s s0 c), integral_const_mul, cen, mul_zero, zero_add] at m
    exact m.trans ((h.le s s0 c).trans (Real.exp_le_exp.mpr (by linarith)))
  · have m := integral_mono (ie t) (i8.const_mul (Real.exp (2 * s))) (big t)
    rw [integral_const_mul] at m
    refine m.trans ((mul_le_mul_of_nonneg_left (h.le (1 / 8) (by norm_num) le_rfl) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
end GaussianCenters
#print axioms GaussianCenters.sub_of_heavy
