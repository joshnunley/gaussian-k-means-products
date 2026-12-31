import Mathlib
/-! **Mehler's kernel in one variable** as a mean of a complex exponential. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {s x y : ℝ}

/-- The density of a correlated normal variable with respect to the standard normal law. -/
def dens (s x y : ℝ) : ℝ := (√(1 - s ^ 2))⁻¹ * Real.exp ((2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * (1 - s ^ 2)))

theorem room_pos (h0 : 0 ≤ s) (h1 : s < 1) : 0 < 1 - s ^ 2 := by nlinarith

theorem dens_pos (h0 : 0 ≤ s) (h1 : s < 1) : 0 < dens s x y := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (room_pos h0 h1))) (Real.exp_pos _)

theorem dens_meas (s x : ℝ) : Measurable (dens s x) := by unfold dens; fun_prop

/-- The law of a correlated normal variable. -/
theorem dens_law (h0 : 0 ≤ s) (h1 : s < 1) (x : ℝ) :
    (gaussianReal 0 1).map (fun z => s * x + √(1 - s ^ 2) * z) = (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (dens s x y) := by
  have p := room_pos h0 h1
  have e : (fun z => s * x + √(1 - s ^ 2) * z) = (fun z => s * x + z) ∘ fun z => √(1 - s ^ 2) * z := rfl
  have v : NNReal.mk (√(1 - s ^ 2) ^ 2) (sq_nonneg _) * 1 = (1 - s ^ 2).toNNReal := by
    ext; rw [mul_one, NNReal.coe_mk]; rw [Real.sq_sqrt p.le, Real.coe_toNNReal _ p.le]
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, v,
    gaussianReal_of_var_ne_zero _ (by simpa using p), gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF 0 1) (dens_meas s x).ennreal_ofReal]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, gaussianPDFReal, dens, Real.coe_toNNReal _ p.le]
  congr 1
  have q := Real.sqrt_pos.mpr p
  have s1 : √(2 * Real.pi * (1 - s ^ 2)) = √(2 * Real.pi) * √(1 - s ^ 2) := Real.sqrt_mul (by positivity) _
  rw [s1, NNReal.coe_one, mul_one, mul_inv]
  have e2 : Real.exp (-(y - s * x) ^ 2 / (2 * (1 - s ^ 2))) = Real.exp (-(y - 0) ^ 2 / (2 * 1)) * Real.exp ((2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * (1 - s ^ 2))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e2]; ring

/-- A complex exponential of a standard normal variable. -/
theorem normal_cexp (z : ℂ) : ∫ w : ℝ, Complex.exp (z * w) ∂gaussianReal 0 1 = Complex.exp (z ^ 2 / 2) := by
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
  rw [complexMGF] at h
  simp only [id] at h
  rw [h]; congr 1; push_cast; ring

/-- **Mehler's kernel.** -/
theorem mehler (h0 : 0 ≤ s) (h1 : s < 1) (x y : ℝ) :
    ∫ w : ℝ, ∫ v : ℝ, Complex.exp (s * ((x + w * Complex.I) * (y + v * Complex.I))) ∂gaussianReal 0 1 ∂gaussianReal 0 1 = dens s x y := by
  have p := room_pos h0 h1
  have q := Real.sqrt_pos.mpr p
  have a (w : ℝ) : ∫ v : ℝ, Complex.exp (s * ((x + w * Complex.I) * (y + v * Complex.I))) ∂gaussianReal 0 1 = Complex.exp (s * (x + w * Complex.I) * y - s ^ 2 * (x + w * Complex.I) ^ 2 / 2) := by
    have e (v : ℝ) : Complex.exp (s * ((x + w * Complex.I) * (y + v * Complex.I))) = Complex.exp (s * (x + w * Complex.I) * y) * Complex.exp ((s * (x + w * Complex.I) * Complex.I) * v) := by
      rw [← Complex.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_const_mul, normal_cexp, ← Complex.exp_add]
    congr 1
    have : (s * (x + w * Complex.I) * Complex.I : ℂ) ^ 2 = -(s ^ 2 * (x + w * Complex.I) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [this]; ring
  simp only [a]
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have b (w : ℝ) : gaussianPDFReal 0 1 w • Complex.exp (s * (x + w * Complex.I) * y - s ^ 2 * (x + w * Complex.I) ^ 2 / 2) =
      ((√(2 * Real.pi))⁻¹ : ℝ) * Complex.exp (((-(1 - s ^ 2) / 2 : ℝ) : ℂ) * (w:ℂ) ^ 2 + ((s * y - s ^ 2 * x : ℝ) * Complex.I) * w + ((s * x * y - s ^ 2 * x ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [gaussianPDFReal, Complex.real_smul, Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2
    · simp
    · push_cast
      have : (x + w * Complex.I : ℂ) ^ 2 = x ^ 2 + 2 * x * w * Complex.I - w ^ 2 := by
        have := Complex.I_sq
        linear_combination (w:ℂ) ^ 2 * this
      rw [this]; ring
  simp only [b]
  rw [integral_const_mul, integral_cexp_quadratic (by rw [Complex.ofReal_re]; linarith)]
  have c1 : ((Real.pi : ℂ) / -((-(1 - s ^ 2) / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * Real.pi) * (√(1 - s ^ 2))⁻¹ : ℝ) : ℂ) := by
    have : ((Real.pi : ℂ) / -((-(1 - s ^ 2) / 2 : ℝ) : ℂ)) = ((2 * Real.pi / (1 - s ^ 2) : ℝ) : ℂ) := by
      push_cast
      have : (1 - (s:ℂ) ^ 2) ≠ 0 := by exact_mod_cast p.ne'
      field_simp
    rw [this, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), div_eq_mul_inv]
  have c2 : (((s * x * y - s ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) - ((s * y - s ^ 2 * x : ℝ) * Complex.I) ^ 2 / (4 * ((-(1 - s ^ 2) / 2 : ℝ) : ℂ))) = (((2 * s * x * y - s ^ 2 * x ^ 2 - s ^ 2 * y ^ 2) / (2 * (1 - s ^ 2)) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    have : (1 - (s:ℂ) ^ 2) ≠ 0 := by exact_mod_cast p.ne'
    field_simp
    ring
  rw [c1, c2, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, dens]
  congr 1
  have : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
end GaussianCenters
#print axioms GaussianCenters.dens_law
#print axioms GaussianCenters.mehler
