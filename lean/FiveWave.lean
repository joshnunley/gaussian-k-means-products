import FiveSlope
/-! **Waves.** A sine and a centered cosine of the score in a direction have together an agreement which
is an exponential of the quadratic form of the covariance in that direction. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-- The quadratic form of a matrix. -/
def quad (v : Ev r) (R : Mt r) : ℝ := v.ofLp ⬝ᵥ R *ᵥ v.ofLp

theorem quad_add (v : Ev r) (R S : Mt r) : quad v (R + S) = quad v R + quad v S := by simp [quad, add_mulVec, dotProduct_add]
theorem quad_sub (v : Ev r) (R S : Mt r) : quad v (R - S) = quad v R - quad v S := by simp [quad, sub_mulVec, dotProduct_sub]
theorem quad_one (v : Ev r) : quad v 1 = ‖v‖ ^ 2 := by
  rw [quad, one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
theorem quad_nonneg (v : Ev r) {R : Mt r} (h : 0 ≤ R) : 0 ≤ quad v R := by
  have := (nonneg_iff_posSemidef.mp h).dotProduct_mulVec_nonneg v.ofLp
  simpa [quad] using this
theorem quad_mono (v : Ev r) : Monotone (quad v) := fun R S h => by
  have := quad_nonneg v (sub_nonneg.mpr h); rw [quad_sub] at this; linarith
theorem quad_smul_vec (c : ℝ) (v : Ev r) (R : Mt r) : quad (c • v) R = c ^ 2 * quad v R := by
  simp only [quad, ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem waves (v : Ev r) {R : Mt r} (h : 0 ≤ R) :
    (∫ g, Real.cos ⟪v, g⟫ ∂gau R) = Real.exp (-quad v R / 2) ∧ (∫ g, Real.sin ⟪v, g⟫ ∂gau R) = 0 := by
  have c := charFun_multivariateGaussian (μ := (0 : Ev r)) (nonneg_iff_posSemidef.mp h) v
  rw [charFun_apply] at c
  have m1 : Measurable fun g : Ev r => ⟪v, g⟫ := by fun_prop
  have i : Integrable (fun g : Ev r => Complex.exp ((⟪g, v⟫ : ℝ) * Complex.I)) (gau R) :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun g => by rw [Complex.norm_exp_ofReal_mul_I])
  have e : Complex.exp ((⟪v, (0 : Ev r)⟫ : ℝ) * Complex.I - ((v.ofLp ⬝ᵥ R *ᵥ v.ofLp : ℝ) : ℂ) / 2) = ((Real.exp (-quad v R / 2) : ℝ) : ℂ) := by
    rw [inner_zero_right, Complex.ofReal_exp]; congr 1; push_cast [quad]; ring
  have c' : ∫ g, Complex.exp ((⟪g, v⟫ : ℝ) * Complex.I) ∂gau R = ((Real.exp (-quad v R / 2) : ℝ) : ℂ) := by
    rw [← e]; exact c.trans (by push_cast; rfl)
  have re := congrArg Complex.re c'
  have im := congrArg Complex.im c'
  rw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re i] at re
  rw [Complex.ofReal_im, ← RCLike.im_eq_complex_im, ← integral_im i] at im
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at re im
  exact ⟨by simpa only [real_inner_comm] using re, by simpa only [real_inner_comm] using im⟩

/-- The two parts of a wave. -/
def swave (v : Ev r) (x : Ev r) : ℝ := Real.sin ⟪v, x⟫
def cwave (v : Ev r) (x : Ev r) : ℝ := Real.cos ⟪v, x⟫ - Real.exp (-‖v‖ ^ 2 / 2)

theorem sin_int (v : Ev r) (γ : Measure (Ev r)) [IsFiniteMeasure γ] : Integrable (fun g => Real.sin ⟪v, g⟫) γ :=
  bdd_int (by fun_prop) fun g => Real.abs_sin_le_one _
theorem cos_int (v : Ev r) (γ : Measure (Ev r)) [IsFiniteMeasure γ] : Integrable (fun g => Real.cos ⟪v, g⟫) γ :=
  bdd_int (by fun_prop) fun g => Real.abs_cos_le_one _

theorem swave_fine (v : Ev r) : Fine (swave v) where
  tame := ⟨‖v‖, 1, fun x y => by
    have a : |Real.sin ⟪v, x⟫ - Real.sin ⟪v, y⟫| ≤ |⟪v, x⟫ - ⟪v, y⟫| := by
      have := Real.lipschitzWith_sin.dist_le_mul ⟪v, x⟫ ⟪v, y⟫
      simpa [Real.dist_eq] using this
    have b := abs_real_inner_le_norm v (x - y)
    rw [inner_sub_right] at b
    have := (abs_le.mp (a.trans b)).2
    unfold swave; linarith, fun x => Real.abs_sin_le_one _⟩
  cen := (waves v zero_le_one).2

theorem cwave_fine (v : Ev r) : Fine (cwave v) where
  tame := ⟨‖v‖, 2, fun x y => by
    have a : |Real.cos ⟪v, x⟫ - Real.cos ⟪v, y⟫| ≤ |⟪v, x⟫ - ⟪v, y⟫| := by
      have := Real.lipschitzWith_cos.dist_le_mul ⟪v, x⟫ ⟪v, y⟫
      simpa [Real.dist_eq] using this
    have b := abs_real_inner_le_norm v (x - y)
    rw [inner_sub_right] at b
    have := (abs_le.mp (a.trans b)).2
    unfold cwave; linarith, fun x => by
    refine (abs_sub _ _).trans ?_
    have a := Real.abs_cos_le_one ⟪v, x⟫
    have b : Real.exp (-‖v‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖v‖; linarith)
    rw [abs_of_pos (Real.exp_pos (-‖v‖ ^ 2 / 2))]; linarith⟩
  cen := by
    have e : ∫ g, cwave v g ∂gau (1 : Mt r) = (∫ g, Real.cos ⟪v, g⟫ ∂gau (1 : Mt r)) - ∫ _, Real.exp (-‖v‖ ^ 2 / 2) ∂gau (1 : Mt r) :=
      integral_sub (cos_int v _) (integrable_const _)
    rw [e, (waves v zero_le_one).1, quad_one]; simp

/-- **The agreement of a wave.** -/
theorem wave_agree (v : Ev r) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    agree (swave v) R + agree (cwave v) R = Real.exp (-‖v‖ ^ 2) * (Real.exp (quad v R) - 1) := by
  have w := waves v (sub_nonneg.mpr h1)
  have w0 := waves v h0
  set e := Real.exp (-quad v (1 - R) / 2) with he
  set c := Real.exp (-‖v‖ ^ 2 / 2) with hc
  have s (g : Ev r) : ∫ g', swave v (g + g') ∂gau (1 - R) = Real.sin ⟪v, g⟫ * e := by
    have q (g' : Ev r) : swave v (g + g') = Real.sin ⟪v, g⟫ * Real.cos ⟪v, g'⟫ + Real.cos ⟪v, g⟫ * Real.sin ⟪v, g'⟫ := by
      rw [swave, inner_add_right, Real.sin_add]
    simp only [q]
    rw [integral_add ((cos_int v _).const_mul _) ((sin_int v _).const_mul _), integral_const_mul, integral_const_mul, w.1, w.2]; ring
  have t (g : Ev r) : ∫ g', cwave v (g + g') ∂gau (1 - R) = Real.cos ⟪v, g⟫ * e - c := by
    have q (g' : Ev r) : cwave v (g + g') = (Real.cos ⟪v, g⟫ * Real.cos ⟪v, g'⟫ - Real.sin ⟪v, g⟫ * Real.sin ⟪v, g'⟫) - c := by
      rw [cwave, inner_add_right, Real.cos_add]
    simp only [q]
    have i1 : Integrable (fun g' => Real.cos ⟪v, g⟫ * Real.cos ⟪v, g'⟫ - Real.sin ⟪v, g⟫ * Real.sin ⟪v, g'⟫) (gau (1 - R)) := ((cos_int v _).const_mul _).sub ((sin_int v _).const_mul _)
    rw [integral_sub i1 (integrable_const _), integral_sub ((cos_int v _).const_mul _) ((sin_int v _).const_mul _), integral_const_mul, integral_const_mul, w.1, w.2]
    simp
  have m1 : Measurable fun g : Ev r => ⟪v, g⟫ := by fun_prop
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by have := quad_nonneg v (sub_nonneg.mpr h1); linarith)
  have c0 : 0 < c := Real.exp_pos _
  have c1 : c ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖v‖; linarith)
  have i1 : Integrable (fun g => (Real.sin ⟪v, g⟫ * e) ^ 2) (gau R) := bdd_int (C := 1) (by fun_prop) fun g => by
    rw [abs_pow, abs_mul, abs_of_pos e0]
    exact pow_le_one₀ (by positivity) (mul_le_one₀ (Real.abs_sin_le_one _) e0.le e1)
  have i2 : Integrable (fun g => (Real.cos ⟪v, g⟫ * e - c) ^ 2) (gau R) := bdd_int (C := 2 ^ 2) (by fun_prop) fun g => by
    rw [abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
    rw [abs_mul, abs_of_pos e0, abs_of_pos c0]
    have := mul_le_one₀ (Real.abs_cos_le_one ⟪v, g⟫) e0.le e1
    linarith
  have ec : e * Real.exp (-quad v R / 2) = c := by
    rw [he, hc, ← Real.exp_add, quad_sub, quad_one]; congr 1; ring
  have e2 : e ^ 2 = Real.exp (-‖v‖ ^ 2) * Real.exp (quad v R) := by
    rw [he, ← Real.exp_nat_mul, ← Real.exp_add, quad_sub, quad_one]; congr 1; push_cast; ring
  have c2 : c ^ 2 = Real.exp (-‖v‖ ^ 2) := by rw [hc, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [agree, s, t]
  rw [← integral_add i1 i2]
  have q (g : Ev r) : (Real.sin ⟪v, g⟫ * e) ^ 2 + (Real.cos ⟪v, g⟫ * e - c) ^ 2 = (e ^ 2 + c ^ 2) - 2 * e * c * Real.cos ⟪v, g⟫ := by
    linear_combination e ^ 2 * Real.sin_sq_add_cos_sq ⟪v, g⟫
  simp only [q]
  rw [integral_sub (integrable_const _) ((cos_int v _).const_mul _), integral_const_mul, w0.1]
  simp only [integral_const, probReal_univ, one_smul]
  linear_combination e2 - c2 - 2 * c * ec
end GaussianCenters
#print axioms GaussianCenters.wave_agree
