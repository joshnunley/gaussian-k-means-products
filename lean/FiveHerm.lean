import FiveMehler
import FiveRise
/-! **Correlated normal vectors.** The mean of a product is a power series in the correlation,
with nonnegative coefficients. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {s : ℝ} {f : (Fin r → ℝ) → ℝ} {C : ℝ}

/-- The density in several variables. -/
def denser (s : ℝ) (x y : Fin r → ℝ) : ℝ := ∏ i, dens s (x i) (y i)

theorem denser_law (h0 : 0 ≤ s) (h1 : s < 1) (x : Fin r → ℝ) :
    (gauss (Fin r)).map (fun z i => s * x i + √(1 - s ^ 2) * z i) = (gauss (Fin r)).withDensity fun y => ENNReal.ofReal (denser s x y) := by
  have m (i : Fin r) : Measurable fun z : ℝ => s * x i + √(1 - s ^ 2) * z := by fun_prop
  have pr (i : Fin r) : IsProbabilityMeasure ((gaussianReal 0 1).map fun z : ℝ => s * x i + √(1 - s ^ 2) * z) := Measure.isProbabilityMeasure_map (m i).aemeasurable
  have e := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 1) (f := fun i z => s * x i + √(1 - s ^ 2) * z) fun i => (m i).aemeasurable
  change (Measure.pi fun _ : Fin r => gaussianReal 0 1).map (fun z i => s * x i + √(1 - s ^ 2) * z i) = _
  rw [e]
  refine Measure.pi_eq fun t ht => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), ← lintegral_indicator (MeasurableSet.univ_pi ht)]
  have k (y : Fin r → ℝ) : (Set.pi univ t).indicator (fun y => ENNReal.ofReal (denser s x y)) y = ∏ i, (t i).indicator (fun v => ENNReal.ofReal (dens s (x i) v)) (y i) := by
    by_cases hy : y ∈ Set.pi univ t
    · rw [indicator_of_mem hy, denser, ENNReal.ofReal_prod_of_nonneg fun i _ => (dens_pos h0 h1).le]
      exact Finset.prod_congr rfl fun i _ => by rw [indicator_of_mem (hy i (mem_univ i))]
    · rw [indicator_of_notMem hy]
      simp only [Set.mem_pi, mem_univ, true_imp_iff, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp only [k]
  have mk (i : Fin r) : Measurable ((t i).indicator fun v => ENNReal.ofReal (dens s (x i) v)) := (dens_meas s (x i)).ennreal_ofReal.indicator (ht i)
  have q := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun (i : Fin r) (y : Fin r → ℝ) => (t i).indicator (fun v => ENNReal.ofReal (dens s (x i) v)) (y i))
    (iIndepFun_pi (μ := fun _ : Fin r => gaussianReal 0 1) fun i => (mk i).aemeasurable) fun i => (mk i).comp (measurable_pi_apply i)
  refine q.trans (Finset.prod_congr rfl fun i _ => ?_)
  have ev := (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) i).lintegral_comp (mk i)
  refine ev.trans ?_
  rw [lintegral_indicator (ht i), ← withDensity_apply _ (ht i), dens_law h0 h1]

theorem denser_meas (s : ℝ) (x : Fin r → ℝ) : Measurable (denser s x) := by
  have : Measurable fun y : Fin r → ℝ => ∏ i, dens s (x i) (y i) := Finset.measurable_fun_prod _ fun i _ => (dens_meas s (x i)).comp (measurable_pi_apply i)
  exact this

theorem denser_int (h0 : 0 ≤ s) (h1 : s < 1) (mf : Measurable f) (x : Fin r → ℝ) :
    ∫ z, f (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) = ∫ y, denser s x y * f y ∂gauss (Fin r) := by
  have m : Measurable fun (z : Fin r → ℝ) i => s * x i + √(1 - s ^ 2) * z i := by fun_prop
  rw [← integral_map m.aemeasurable mf.aestronglyMeasurable, denser_law h0 h1,
    integral_withDensity_eq_integral_toReal_smul (denser_meas s x).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  have p : 0 ≤ denser s x y := Finset.prod_nonneg fun i _ => (dens_pos h0 h1).le
  rw [ENNReal.toReal_ofReal p]

/-- A pair of vectors as a complex vector. -/
def cx (p : (Fin r → ℝ) × (Fin r → ℝ)) (i : Fin r) : ℂ := p.1 i + p.2 i * Complex.I

/-- The bilinear product. -/
def bil (p q : (Fin r → ℝ) × (Fin r → ℝ)) : ℂ := ∑ i, cx p i * cx q i

/-- **Mehler's kernel in several variables.** -/
theorem denser_mehler (h0 : 0 ≤ s) (h1 : s < 1) (x y : Fin r → ℝ) :
    ∫ w, ∫ v, Complex.exp (s * bil (x, w) (y, v)) ∂gauss (Fin r) ∂gauss (Fin r) = denser s x y := by
  have e (w v : Fin r → ℝ) : Complex.exp (s * bil (x, w) (y, v)) = ∏ i, Complex.exp (s * ((x i + w i * Complex.I) * (y i + v i * Complex.I))) := by
    rw [← Complex.exp_sum, bil, Finset.mul_sum]; rfl
  simp only [e]
  have a (w : Fin r → ℝ) : ∫ v, ∏ i, Complex.exp (s * ((x i + w i * Complex.I) * (y i + v i * Complex.I))) ∂gauss (Fin r) = ∏ i, ∫ v : ℝ, Complex.exp (s * ((x i + w i * Complex.I) * (y i + v * Complex.I))) ∂gaussianReal 0 1 :=
    integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (v : ℝ) => Complex.exp (s * ((x i + w i * Complex.I) * (y i + v * Complex.I))))
  simp only [a]
  have b := integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ : Fin r => gaussianReal 0 1) (fun i (w : ℝ) => ∫ v : ℝ, Complex.exp (s * ((x i + w * Complex.I) * (y i + v * Complex.I))) ∂gaussianReal 0 1)
  refine b.trans ?_
  simp only [mehler h0 h1]
  rw [denser, Complex.ofReal_prod]

/-! ### Bounds -/

/-- The square of the length of a vector. -/
def len (x : Fin r → ℝ) : ℝ := ∑ i, x i ^ 2

theorem len_nonneg (x : Fin r → ℝ) : 0 ≤ len x := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem len_meas : Measurable (len (r := r)) := by unfold len; fun_prop

theorem len_int {t : ℝ} (ht : t < 1 / 2) : Integrable (fun x : Fin r → ℝ => Real.exp (t * len x)) (gauss (Fin r)) := by
  have val := Access.Exposure.integral_exp_sq ht
  have one : Integrable (fun y : ℝ => Real.exp (t * y ^ 2)) (gaussianReal 0 1) := by
    by_contra no
    rw [integral_undef no] at val
    have : 0 < √(1 / (1 - 2 * t)) := Real.sqrt_pos.mpr (one_div_pos.mpr (by linarith))
    linarith
  have := Integrable.fintype_prod (μ := fun _ : Fin r => gaussianReal 0 1) (f := fun _ (y : ℝ) => Real.exp (t * y ^ 2)) fun _ => one
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [len]
  rw [Finset.mul_sum, Real.exp_sum]

/-- The square of the length of a pair. -/
def len2 (p : (Fin r → ℝ) × (Fin r → ℝ)) : ℝ := len p.1 + len p.2

theorem len2_nonneg (p : (Fin r → ℝ) × (Fin r → ℝ)) : 0 ≤ len2 p := add_nonneg (len_nonneg _) (len_nonneg _)
theorem len2_meas : Measurable (len2 (r := r)) := (len_meas.comp measurable_fst).add (len_meas.comp measurable_snd)

/-- The law of pairs. -/
abbrev twin (r : ℕ) : Measure ((Fin r → ℝ) × (Fin r → ℝ)) := (gauss (Fin r)).prod (gauss (Fin r))

theorem len2_int {t : ℝ} (ht : t < 1 / 2) : Integrable (fun p => Real.exp (t * len2 p)) (twin r) := by
  refine ((len_int ht).mul_prod (len_int ht)).congr (Eventually.of_forall fun p => ?_)
  simp only [len2]; rw [mul_add, Real.exp_add]

theorem cx_sq (p : (Fin r → ℝ) × (Fin r → ℝ)) (i : Fin r) : ‖cx p i‖ ^ 2 = p.1 i ^ 2 + p.2 i ^ 2 := by
  rw [cx, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

theorem cx_le (p : (Fin r → ℝ) × (Fin r → ℝ)) (i : Fin r) : ‖cx p i‖ ≤ 1 + len2 p := by
  have a : p.1 i ^ 2 ≤ len p.1 := Finset.single_le_sum (f := fun i => p.1 i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have b : p.2 i ^ 2 ≤ len p.2 := Finset.single_le_sum (f := fun i => p.2 i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have c := cx_sq p i
  have : ‖cx p i‖ ^ 2 ≤ len2 p := by rw [c]; exact add_le_add a b
  nlinarith [sq_nonneg (‖cx p i‖ - 1)]

theorem bil_le (p q : (Fin r → ℝ) × (Fin r → ℝ)) : ‖bil p q‖ ≤ (len2 p + len2 q) / 2 := by
  refine (norm_sum_le _ _).trans ?_
  have l (p : (Fin r → ℝ) × (Fin r → ℝ)) : len2 p = ∑ i, ‖cx p i‖ ^ 2 := by
    simp only [cx_sq, len2, len]; rw [Finset.sum_add_distrib]
  rw [l, l, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]; nlinarith [sq_nonneg (‖cx p i‖ - ‖cx q i‖)]

theorem cx_meas (i : Fin r) : Measurable fun p : (Fin r → ℝ) × (Fin r → ℝ) => cx p i := by unfold cx; fun_prop
theorem bil_meas : Measurable fun p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ)) => bil p.1 p.2 :=
  Finset.measurable_fun_sum _ fun i _ => ((cx_meas i).comp measurable_fst).mul ((cx_meas i).comp measurable_snd)

/-- Functions with linear growth on coordinates. -/
structure Slow (C : ℝ) (f : (Fin r → ℝ) → ℝ) : Prop where
  meas : Measurable f
  le : ∀ x, |f x| ≤ C * (1 + len x)

namespace Slow
theorem pos (h : Slow C f) : 0 ≤ C := by
  have := (abs_nonneg _).trans (h.le 0)
  simpa [len] using this

/-- Exponential weights below the critical one. -/
theorem weight (h : Slow C f) {t : ℝ} (ht : t < 1 / 2) : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => |f p.1| * Real.exp (t * len2 p)) (twin r) := by
  set u := (1 / 2 - t) / 2 with hu
  have u0 : 0 < u := by rw [hu]; linarith
  refine ((len2_int (r := r) (show t + u < 1 / 2 by rw [hu]; linarith)).const_mul (C * (1 + u⁻¹))).mono' (((h.meas.comp measurable_fst).abs).mul (len2_meas.const_mul t).exp).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have C0 := h.pos
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, Real.exp_add, mul_comm (Real.exp _) (Real.exp _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((h.le p.1).trans ?_) (Real.exp_pos _).le
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C0
  have a := Real.add_one_le_exp (u * len2 p)
  have b : len p.1 ≤ len2 p := le_add_of_nonneg_right (len_nonneg _)
  have c := len2_nonneg p
  have d : 1 + len2 p ≤ (1 + u⁻¹) * (u * len2 p + 1) := by
    have : (1 + u⁻¹) * (u * len2 p + 1) = 1 + len2 p + u * len2 p + u⁻¹ := by field_simp; ring
    rw [this]; have := inv_pos.mpr u0; have := mul_nonneg u0.le c; linarith
  exact (by linarith : 1 + len p.1 ≤ 1 + len2 p).trans (d.trans (mul_le_mul_of_nonneg_left a (by positivity)))
end Slow
end GaussianCenters
#print axioms GaussianCenters.denser_mehler
#print axioms GaussianCenters.denser_int
#print axioms GaussianCenters.Slow.weight
