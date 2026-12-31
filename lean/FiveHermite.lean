import FiveLinear
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
/-! **Hermite polynomials**: Gaussian integration by parts for Lipschitz functions, and the complex moment formula. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- The standard normal density. -/
def bell (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem bell_eq (x : ℝ) : bell x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by simp [bell, gaussianPDFReal_def]
theorem bell_pos (x : ℝ) : 0 < bell x := gaussianPDFReal_pos _ _ _ one_ne_zero
theorem bell_deriv (x : ℝ) : HasDerivAt bell (-(x * bell x)) x := by
  have a : HasDerivAt (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) ((√(2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-(2 * x) / 2))) x := by
    have := ((((hasDerivAt_id x).fun_pow 2).fun_neg).div_const 2).exp.const_mul (√(2 * Real.pi))⁻¹
    simpa using this
  have e : bell = fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := funext bell_eq
  rw [e]
  convert a using 1
  simp only; ring
theorem bell_cont : Continuous bell := continuous_iff_continuousAt.mpr fun x => (bell_deriv x).continuousAt

theorem normal_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : ∫ x, f x ∂gaussianReal 0 1 = ∫ x, bell x • f x := integral_gaussianReal_eq_integral_smul one_ne_zero

theorem normal_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} : Integrable f (gaussianReal 0 1) ↔ Integrable fun x => bell x • f x := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1) (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]; rfl

/-- The Hermite polynomials as functions. -/
def herm (n : ℕ) (x : ℝ) : ℝ := aeval x (hermite n)

theorem herm_zero (x : ℝ) : herm 0 x = 1 := by simp [herm]
theorem herm_one (x : ℝ) : herm 1 x = x := by simp [herm]

theorem hermite_derivative : ∀ n : ℕ, derivative (hermite (n + 1)) = (n + 1 : ℤ[X]) * hermite n
  | 0 => by simp
  | n + 1 => by
    have a := hermite_derivative n
    have b := hermite_succ n
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, a, derivative_mul, ← sub_eq_zero]
    have c : derivative (n + 1 : ℤ[X]) = 0 := by simp
    rw [c, zero_mul, zero_add, b]
    push_cast; ring

theorem herm_deriv (n : ℕ) (x : ℝ) : HasDerivAt (herm (n + 1)) ((n + 1) * herm n x) x := by
  have := (hermite (n + 1)).hasDerivAt_aeval x
  have e : aeval x (derivative (hermite (n + 1))) = (n + 1) * herm n x := by rw [hermite_derivative]; simp [herm]
  rw [e] at this
  exact this

theorem herm_deriv' (n : ℕ) (x : ℝ) : HasDerivAt (herm n) (x * herm n x - herm (n + 1) x) x := by
  have := (hermite n).hasDerivAt_aeval x
  have e : aeval x (derivative (hermite n)) = x * herm n x - herm (n + 1) x := by simp only [herm, hermite_succ, map_sub, map_mul, aeval_X]; ring
  rwa [e] at this

theorem herm_succ (n : ℕ) (x : ℝ) : herm (n + 2) x = x * herm (n + 1) x - (n + 1) * herm n x := by
  have := (herm_deriv' (n + 1) x).unique (herm_deriv n x)
  linarith

theorem herm_cont (n : ℕ) : Continuous (herm n) := continuous_iff_continuousAt.mpr fun x => (herm_deriv' n x).continuousAt

/-- The weighted Hermite polynomials form a chain of derivatives. -/
theorem herm_bell (n : ℕ) (x : ℝ) : HasDerivAt (fun x => herm n x * bell x) (-(herm (n + 1) x * bell x)) x := by
  have a := (herm_deriv' n x).fun_mul (bell_deriv x)
  have e : (x * herm n x - herm (n + 1) x) * bell x + herm n x * -(x * bell x) = -(herm (n + 1) x * bell x) := by ring
  rw [e] at a
  exact a

theorem grow_add {f g : ℝ → ℝ} (hf : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x : ℝ, |f x| ≤ C * (1 + |x|) ^ k) (hg : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x : ℝ, |g x| ≤ C * (1 + |x|) ^ k) :
    ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x : ℝ, |f x + g x| ≤ C * (1 + |x|) ^ k := by
  obtain ⟨C, k, C0, h⟩ := hf
  obtain ⟨D, l, D0, g⟩ := hg
  refine ⟨C + D, max k l, by positivity, fun x => ?_⟩
  have b : (1:ℝ) ≤ 1 + |x| := by linarith [abs_nonneg x]
  have h1 := (h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (le_max_left k l)) C0)
  have h2 := (g x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (le_max_right k l)) D0)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Polynomials grow at most like a power. -/
theorem poly_grow (p : ℤ[X]) : ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ x : ℝ, |aeval x p| ≤ C * (1 + |x|) ^ k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, k, C0, h⟩ := grow_add hp hq
    exact ⟨C, k, C0, fun x => by rw [map_add]; exact h x⟩
  | monomial n a =>
    refine ⟨|(a:ℝ)|, n, abs_nonneg _, fun x => ?_⟩
    rw [aeval_monomial, abs_mul, abs_pow]
    simp only [algebraMap_int_eq, eq_intCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg x]) n) (abs_nonneg _)

theorem power_int (k : ℕ) : Integrable (fun x : ℝ => (1 + |x|) ^ k) (gaussianReal 0 1) := by
  have c : MemLp (fun _ : ℝ => (1:ℝ)) (k : ℝ≥0∞) (gaussianReal 0 1) := memLp_const 1
  have d : MemLp (fun x : ℝ => |x|) (k : ℝ≥0∞) (gaussianReal 0 1) := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)).norm
  have a : MemLp (fun x : ℝ => 1 + |x|) (k : ℝ≥0∞) (gaussianReal 0 1) := c.add d
  have b := a.integrable_norm_pow'
  refine b.congr (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 + |x|)]

/-- Functions of polynomial growth on the line. -/
def Tempered (f : ℝ → ℝ) : Prop := AEStronglyMeasurable f (gaussianReal 0 1) ∧ ∃ C : ℝ, ∃ k : ℕ, ∀ x, |f x| ≤ C * (1 + |x|) ^ k

theorem Tempered.int {f : ℝ → ℝ} (h : Tempered f) : Integrable f (gaussianReal 0 1) := by
  obtain ⟨m, C, k, b⟩ := h
  exact ((power_int k).const_mul C).mono' m (Eventually.of_forall b)

theorem Tempered.mul {f g : ℝ → ℝ} (h : Tempered f) (h' : Tempered g) : Tempered fun x => f x * g x := by
  obtain ⟨m, C, k, b⟩ := h
  obtain ⟨m', C', k', b'⟩ := h'
  refine ⟨m.mul m', C * C', k + k', fun x => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (b x) (b' x) (abs_nonneg _) ((abs_nonneg _).trans (b x))

theorem herm_tempered (n : ℕ) : Tempered (herm n) := by
  obtain ⟨C, k, -, h⟩ := poly_grow (hermite n)
  exact ⟨(herm_cont n).aestronglyMeasurable, C, k, h⟩

theorem lipschitz_tempered {F : ℝ → ℝ} {K : ℝ≥0} (h : LipschitzWith K F) : Tempered F := by
  refine ⟨h.continuous.aestronglyMeasurable, |F 0| + K, 1, fun x => ?_⟩
  have := h.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at this
  have t : |F x| ≤ |F 0| + |F x - F 0| := by have := abs_add_le (F 0) (F x - F 0); rwa [add_sub_cancel] at this
  rw [pow_one]
  nlinarith [abs_nonneg (F 0), abs_nonneg x, K.coe_nonneg]

/-- A tempered function times the density vanishes at infinity. -/
theorem Tempered.vanish {f : ℝ → ℝ} (h : Tempered f) : Tendsto (fun x => f x * bell x) atTop (𝓝 0) ∧ Tendsto (fun x => f x * bell x) atBot (𝓝 0) := by
  obtain ⟨-, C, k, b⟩ := h
  have big : Tendsto (fun x : ℝ => (1 + x) ^ k * bell x) atTop (𝓝 0) := by
    have p := ((1 + X : ℝ[X]) ^ k).tendsto_div_exp_atTop
    have q := p.const_mul (√(2 * Real.pi))⁻¹
    rw [mul_zero] at q
    refine squeeze_zero' ?_ ?_ q
    · filter_upwards [eventually_ge_atTop 0] with x hx
      exact mul_nonneg (by positivity) (bell_pos x).le
    · filter_upwards [eventually_ge_atTop 2] with x hx
      simp only [eval_pow, eval_add, eval_one, eval_X]
      have q (y : ℝ) : y / Real.exp x = y * Real.exp (-x) := by rw [Real.exp_neg]; rfl
      rw [bell_eq, mul_left_comm, q]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)) (by positivity)
  have big' := big.const_mul C
  rw [mul_zero] at big'
  have sym (x : ℝ) : bell (-x) = bell x := by rw [bell_eq, bell_eq]; congr 2; ring
  constructor
  · refine squeeze_zero_norm' ?_ big'
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bell_pos x), ← mul_assoc]
    have := b x
    rw [abs_of_nonneg hx] at this
    exact mul_le_mul_of_nonneg_right this (bell_pos x).le
  · refine squeeze_zero_norm' ?_ (big'.comp tendsto_neg_atBot_atTop)
    filter_upwards [eventually_le_atBot 0] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bell_pos x), Function.comp_apply, sym, ← mul_assoc]
    have := b x
    rw [abs_of_nonpos hx] at this
    exact mul_le_mul_of_nonneg_right this (bell_pos x).le

/-- **Gaussian integration by parts** against a Hermite polynomial for a Lipschitz function. -/
theorem stein_line {F : ℝ → ℝ} {K : ℝ≥0} (h : LipschitzWith K F) (n : ℕ) : ∫ x, deriv F x * herm n x ∂gaussianReal 0 1 = ∫ x, F x * herm (n + 1) x ∂gaussianReal 0 1 := by
  have tF := lipschitz_tempered h
  have tD : Tempered (deriv F) := ⟨(measurable_deriv F).aestronglyMeasurable, K, 0, fun x => by rw [pow_zero, mul_one]; exact norm_deriv_le_of_lipschitz h⟩
  have i1 := normal_integrable.mp ((tD.mul (herm_tempered n)).int)
  have i2 := normal_integrable.mp ((tF.mul (herm_tempered (n + 1))).int)
  set G : ℝ → ℝ := fun x => herm n x * bell x with hG
  have dG (x : ℝ) : deriv G x = -(herm (n + 1) x * bell x) := (herm_bell n x).deriv
  have cG' : Continuous (deriv G) := by
    have : deriv G = fun x => -(herm (n + 1) x * bell x) := funext dG
    rw [this]; exact ((herm_cont _).mul bell_cont).neg
  have parts (N : ℕ) : ∫ x in (-(N:ℝ))..N, F x * deriv G x = F N * G N - F (-N) * G (-N) - ∫ x in (-(N:ℝ))..N, deriv F x * G x := by
    refine AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul (h.lipschitzOnWith.absolutelyContinuousOnInterval) ?_
    have cd : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr ⟨fun x => (herm_bell n x).differentiableAt, cG'⟩
    obtain ⟨M, hM⟩ := (isCompact_uIcc (a := -(N:ℝ)) (b := N)).exists_bound_of_continuousOn cG'.continuousOn
    have lip : LipschitzOnWith (Real.toNNReal M) G (uIcc (-(N:ℝ)) N) := by
      refine Convex.lipschitzOnWith_of_nnnorm_deriv_le (fun x _ => (herm_bell n x).differentiableAt) (fun x hx => ?_) (convex_uIcc _ _)
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hM x hx).trans (Real.le_coe_toNNReal M)
    exact lip.absolutelyContinuousOnInterval
  have a1 : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a2 : Tendsto (fun N : ℕ => -(N:ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp a1
  have e1 : ∫ x, deriv F x * herm n x ∂gaussianReal 0 1 = ∫ x, deriv F x * G x := by
    rw [normal_integral]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul, hG]; ring)
  have e2 : ∫ x, F x * herm (n + 1) x ∂gaussianReal 0 1 = -∫ x, F x * deriv G x := by
    rw [normal_integral, ← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul, dG]; ring)
  have j1 : Integrable fun x => deriv F x * G x := i1.congr (Eventually.of_forall fun x => by simp only [smul_eq_mul, hG]; ring)
  have j2 : Integrable fun x => F x * deriv G x := i2.neg.congr (Eventually.of_forall fun x => by simp only [Pi.neg_apply, smul_eq_mul, dG]; ring)
  have l1 := intervalIntegral_tendsto_integral j1 a2 a1
  have l2 := intervalIntegral_tendsto_integral j2 a2 a1
  obtain ⟨v1, v2⟩ := (tF.mul (herm_tempered n)).vanish
  have b1 := v1.comp a1
  have b2 := v2.comp a2
  have l3 := (b1.sub b2).sub l1
  simp only [parts] at l2
  have l4 : Tendsto (fun N : ℕ => F N * G N - F (-N) * G (-N) - ∫ x in (-(N:ℝ))..N, deriv F x * G x) atTop (𝓝 (0 - 0 - ∫ x, deriv F x * G x)) :=
    l3.congr fun N => by simp only [Function.comp_apply, hG]; ring
  have := tendsto_nhds_unique l2 l4
  rw [e1, e2, this]; ring

/-- **The complex moment formula for Hermite polynomials.** -/
theorem wick (x : ℝ) : ∀ n : ℕ, ∫ w : ℝ, ((x : ℂ) + w * Complex.I) ^ n ∂gaussianReal 0 1 = (herm n x : ℂ)
  | 0 => by simp [herm_zero]
  | 1 => by
    have i : Integrable (fun w : ℝ => (w : ℂ) * Complex.I) (gaussianReal 0 1) := by
      have : Integrable (fun w : ℝ => w) (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
      exact this.ofReal.mul_const _
    simp only [pow_one, herm_one]
    have z : ∫ w : ℝ, (w : ℂ) ∂gaussianReal 0 1 = 0 := by rw [integral_complex_ofReal, integral_id_gaussianReal]; simp
    rw [integral_add (integrable_const _) i, integral_mul_const, z]
    simp
  | n + 2 => by
    have a := wick x n
    have b := wick x (n + 1)
    have bd (m : ℕ) (w : ℝ) : ‖((x : ℂ) + w * Complex.I) ^ m‖ ≤ (1 + |x|) ^ m * (1 + |w|) ^ m := by
      rw [norm_pow, ← mul_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans ?_) m
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg x, abs_nonneg w]
    have im (m k : ℕ) : Integrable (fun w : ℝ => (w : ℂ) ^ k * ((x : ℂ) + w * Complex.I) ^ m) (gaussianReal 0 1) := by
      refine ((power_int (k + m)).const_mul ((1 + |x|) ^ m)).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_add]
      have h1 : |w| ^ k ≤ (1 + |w|) ^ k := pow_le_pow_left₀ (abs_nonneg _) (by linarith) k
      calc _ ≤ (1 + |w|) ^ k * ((1 + |x|) ^ m * (1 + |w|) ^ m) := mul_le_mul h1 (bd m w) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    -- integration by parts in the imaginary direction
    have st : ∫ w : ℝ, (w : ℂ) * ((x : ℂ) + w * Complex.I) ^ (n + 1) ∂gaussianReal 0 1 = (n + 1) * Complex.I * ∫ w : ℝ, ((x : ℂ) + w * Complex.I) ^ n ∂gaussianReal 0 1 := by
      have du (w : ℝ) : HasDerivAt (fun w : ℝ => ((x : ℂ) + w * Complex.I) ^ (n + 1)) ((n + 1) * ((x : ℂ) + w * Complex.I) ^ n * Complex.I) w := by
        have := (((Complex.ofRealCLM.hasDerivAt (x := w)).mul_const Complex.I).const_add (x : ℂ)).fun_pow (n + 1)
        simpa using this
      have dv (w : ℝ) : HasDerivAt (fun w : ℝ => (bell w : ℂ)) ((-(w * bell w) : ℝ) : ℂ) w := (bell_deriv w).ofReal_comp
      have k1 := normal_integrable.mp (im (n + 1) 1)
      have k2 := normal_integrable.mp (im n 0)
      have k3 := normal_integrable.mp (im (n + 1) 0)
      have p := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun w : ℝ => ((x : ℂ) + w * Complex.I) ^ (n + 1)) (v := fun w : ℝ => (bell w : ℂ))
        (u' := fun w : ℝ => (n + 1) * ((x : ℂ) + w * Complex.I) ^ n * Complex.I) (v' := fun w : ℝ => ((-(w * bell w) : ℝ) : ℂ)) (fun w _ => du w) (fun w _ => dv w)
        (k1.neg.congr (Eventually.of_forall fun w => by simp only [Pi.neg_apply, Pi.mul_apply, Complex.real_smul]; push_cast; ring))
        ((k2.const_mul ((n + 1) * Complex.I)).congr (Eventually.of_forall fun w => by simp only [Pi.mul_apply, Complex.real_smul]; ring))
        (k3.congr (Eventually.of_forall fun w => by simp only [Pi.mul_apply, Complex.real_smul]; ring))
      rw [normal_integral, normal_integral, ← integral_const_mul]
      have q1 : ∫ w : ℝ, bell w • ((w : ℂ) * ((x : ℂ) + w * Complex.I) ^ (n + 1)) = -∫ w : ℝ, ((x : ℂ) + w * Complex.I) ^ (n + 1) * ((-(w * bell w) : ℝ) : ℂ) := by
        rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun w => by simp only [Complex.real_smul]; push_cast; ring)
      rw [q1, p, neg_neg]
      exact integral_congr_ae (Eventually.of_forall fun w => by simp only [Complex.real_smul]; ring)
    have e (w : ℝ) : ((x : ℂ) + w * Complex.I) ^ (n + 2) = x * ((x : ℂ) + w * Complex.I) ^ (n + 1) + Complex.I * ((w : ℂ) * ((x : ℂ) + w * Complex.I) ^ (n + 1)) := by ring
    simp only [e]
    have i1 : Integrable (fun w : ℝ => ((x : ℂ) + w * Complex.I) ^ (n + 1)) (gaussianReal 0 1) := by simpa using im (n + 1) 0
    have i2 : Integrable (fun w : ℝ => (w : ℂ) * ((x : ℂ) + w * Complex.I) ^ (n + 1)) (gaussianReal 0 1) := by simpa using im (n + 1) 1
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, st, a, b, herm_succ]
    push_cast
    linear_combination ((n : ℂ) + 1) * (herm n x : ℂ) * Complex.I_mul_I
end GaussianCenters
#print axioms GaussianCenters.stein_line
#print axioms GaussianCenters.wick
