import FiveOrth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
/-! **The planar case**: the Gaussian integral over a quadrant, and a criterion for the concavity of `F^{-1/2}`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- The exchange of two coordinates. -/
def swap2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
/-- The integral of `exp (-(x²+y²-2zxy)/2)` over the quadrant. -/
def arcs (z : ℝ) : ℝ := mass (1 - z • swap2)

theorem pair_symm (z : ℝ) : (1 - z • swap2).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap2]

theorem pair_stout {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : Stout (1 - z • swap2) := by
  refine ⟨1 - |z|, sub_pos.mpr (abs_lt.mpr h), fun x => ?_⟩
  simp [form, sqs, swap2, Fin.sum_univ_two]
  have a := abs_mul_abs_self z
  rcases abs_cases z with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1), h.1, h.2]

theorem one_minor (z : ℝ) (i : Fin 2) : minor (1 - z • swap2) i = 1 := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [minor, swap2]

theorem single_mean : mean1 (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 := by
  have st : Stout (1 : Matrix (Fin 1) (Fin 1) ℝ) := ⟨1, one_pos, fun x => by simp [form, sqs]; nlinarith⟩
  have := parts_one (Q := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (by simp [Matrix.IsSymm]) st 0
  simpa [mass_empty] using this

theorem arcs_deriv {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : HasDerivAt arcs ((z * arcs z + 1) / (1 - z ^ 2)) z := by
  have st := pair_stout h
  have a : ∑ k : Fin 2, (1 - z • swap2) 0 k * mean2 (1 - z • swap2) 1 k = mean1 (minor (n := 1) (1 - z • swap2) 0) 0 := parts_two (pair_symm z) st 0 0
  have b : ∑ k : Fin 2, (1 - z • swap2) 1 k * mean2 (1 - z • swap2) 1 k = mass (1 - z • swap2) := parts_same (pair_symm z) st 1
  have d := mass_deriv (P := 1) (R := swap2) st
  rw [one_minor, single_mean] at a
  have q : 0 < 1 - z ^ 2 := by nlinarith [h.1, h.2]
  have c := mean2_comm (1 - z • swap2) 0 1
  have e00 : (1 - z • swap2) 0 0 = 1 := by simp [swap2]
  have e01 : (1 - z • swap2) 0 1 = -z := by simp [swap2]
  have e10 : (1 - z • swap2) 1 0 = -z := by simp [swap2]
  have e11 : (1 - z • swap2) 1 1 = 1 := by simp [swap2]
  have r00 : swap2 0 0 = 0 := rfl
  have r01 : swap2 0 1 = 1 := rfl
  have r10 : swap2 1 0 = 1 := rfl
  have r11 : swap2 1 1 = 0 := rfl
  refine d.congr_deriv ?_
  simp only [Fin.sum_univ_two, e00, e01, e10, e11] at a b
  simp only [Fin.sum_univ_two, r00, r01, r10, r11, arcs]
  rw [eq_div_iff q.ne', ← b, c]
  linear_combination a

theorem arcs_zero : arcs 0 = Real.pi / 2 := by
  have g : ∫ t, Real.exp (-t ^ 2 / 2) ∂ray = √(Real.pi / 2) := by
    have := integral_gaussian_Ioi (1 / 2)
    rw [ray]
    calc _ = ∫ x in Ioi (0:ℝ), Real.exp (-(1 / 2) * x ^ 2) := by congr 1; funext x; congr 1; ring
      _ = √(Real.pi / (1 / 2)) / 2 := this
      _ = _ := by
        rw [show Real.pi / (1 / 2) = 2 ^ 2 * (Real.pi / 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; ring
  have a := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => ray) (𝕜 := ℝ) fun _ t => Real.exp (-t ^ 2 / 2)
  simp only [g, Fin.prod_univ_two, Real.mul_self_sqrt (show 0 ≤ Real.pi / 2 by positivity)] at a
  rw [arcs, mass, orth, ← a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [glow, form, Fin.sum_univ_two, zero_smul, sub_zero, Matrix.one_apply]
  rw [← Real.exp_add]
  simp only [if_true, show (0:Fin 2) ≠ 1 by decide, show (1:Fin 2) ≠ 0 by decide, if_false]
  congr 1; ring

/-- **The planar integral in closed form.** -/
theorem arcs_eq {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : √(1 - z ^ 2) * arcs z = Real.pi / 2 + Real.arcsin z := by
  have q {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : 0 < 1 - z ^ 2 := by nlinarith [h.1, h.2]
  have d {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun z => √(1 - z ^ 2) * arcs z - Real.arcsin z) 0 z := by
    have a : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-(2 * z)) z := by simpa using (hasDerivAt_pow 2 z).const_sub 1
    have b := ((a.sqrt (q h).ne').mul (arcs_deriv h)).sub (Real.hasDerivAt_arcsin h.1.ne' h.2.ne)
    refine b.congr_deriv ?_
    have s := Real.sqrt_pos.mpr (q h)
    have e : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (q h).le
    generalize √(1 - z ^ 2) = w at *
    rw [← e]; field_simp; ring
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo (fun z hz => (d hz).differentiableAt.differentiableWithinAt) fun z hz => (d hz).deriv
  have a := hc z h
  have b := hc 0 ⟨by norm_num, by norm_num⟩
  simp only [arcs_zero, Real.arcsin_zero] at b
  norm_num at b
  linarith

theorem arcs_pos {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : 0 < arcs z := by
  have a := arcs_eq h
  have b := Real.neg_pi_div_two_lt_arcsin.mpr h.1
  have c := Real.sqrt_nonneg (1 - z ^ 2)
  by_contra k
  push Not at k
  nlinarith

/-- The criterion for the concavity of the reciprocal root. -/
theorem conc_root {F F' F'' : ℝ → ℝ} (co : ContinuousOn F (Ico 0 1)) (po : ∀ s ∈ Ico (0:ℝ) 1, 0 < F s) (d1 : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt F (F' s) s) (d2 : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt F' (F'' s) s)
    (b : ∀ s ∈ Ioo (0:ℝ) 1, 3 * F' s ^ 2 ≤ 2 * F s * F'' s) : ConcaveOn ℝ (Ico 0 1) fun s => (√(F s))⁻¹ := by
  have p {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < F s := po s ⟨hs.1.le, hs.2⟩
  have g1 {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun s => (√(F s))⁻¹) (-(F' s) / (2 * √(F s) ^ 3)) s := by
    have r := Real.sqrt_pos.mpr (p hs)
    refine (((d1 s hs).sqrt (p hs).ne').inv r.ne').congr_deriv ?_
    field_simp
  have g2 {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun s => -(F' s) / (2 * √(F s) ^ 3)) ((3 * F' s ^ 2 - 2 * F s * F'' s) / (4 * √(F s) ^ 5)) s := by
    have r := Real.sqrt_pos.mpr (p hs)
    refine ((d2 s hs).neg.div (((d1 s hs).sqrt (p hs).ne').pow 3 |>.const_mul 2) (mul_pos two_pos (pow_pos r 3)).ne').congr_deriv ?_
    have e : F s = √(F s) ^ 2 := (Real.sq_sqrt (p hs).le).symm
    simp only [Pi.pow_apply, Pi.neg_apply]
    generalize √(F s) = q at *
    rw [e]; push_cast; field_simp; ring
  have op : interior (Ico (0:ℝ) 1) = Ioo 0 1 := interior_Ico
  have dd {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt (deriv fun s => (√(F s))⁻¹) ((3 * F' s ^ 2 - 2 * F s * F'' s) / (4 * √(F s) ^ 5)) s :=
    (g2 hs).congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using (g1 ht).deriv)
  refine concaveOn_of_deriv2_nonpos (convex_Ico 0 1) (ContinuousOn.inv₀ (Real.continuous_sqrt.comp_continuousOn co) fun s hs => (Real.sqrt_pos.mpr (po s hs)).ne') ?_ ?_ ?_
  · rw [op]; exact fun s hs => (g1 hs).differentiableAt.differentiableWithinAt
  · rw [op]; exact fun s hs => (dd hs).differentiableAt.differentiableWithinAt
  · rw [op]; intro s hs
    have r := Real.sqrt_pos.mpr (p hs)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [(dd hs).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [b s hs]) (by positivity)

/-- The criterion passes to sums. -/
theorem bent_add {a a' a'' b b' b'' : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ha : 3 * a' ^ 2 ≤ 2 * a * a'') (hb : 3 * b' ^ 2 ≤ 2 * b * b'') : 3 * (a' + b') ^ 2 ≤ 2 * (a + b) * (a'' + b'') := by
  have u : a * b * (2 * (a * b'' + b * a'')) ≥ 6 * a * b * (a' * b') := by
    have e : 0 ≤ 3 * (a * b' - b * a') ^ 2 := by positivity
    have f := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
    have g := mul_le_mul_of_nonneg_left ha (sq_nonneg b)
    nlinarith
  have v : 6 * (a' * b') ≤ 2 * (a * b'' + b * a'') := by
    have := mul_pos a0 b0
    by_contra k
    push Not at k
    nlinarith
  nlinarith
end GaussianCenters
#print axioms GaussianCenters.arcs_eq
#print axioms GaussianCenters.conc_root
