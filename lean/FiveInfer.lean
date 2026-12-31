import FiveSpare
import FiveTag
/-! **What a shared Gaussian vector tells about the winning vertex**: the linear part, and the increment of the prediction matrix. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {δ : ℝ} {f : Ev r → ℝ}

theorem act_flip {D : Mt r} (hD : D.IsHermitian) (x y : Ev r) : ⟪act D x, y⟫ = ⟪x, act D y⟫ := by
  have t : Dᵀ = D := by have := hD.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have a (x y : Ev r) : ⟪x, act D y⟫ = x.ofLp ⬝ᵥ D *ᵥ y.ofLp := by rw [act, inner_toEuclideanCLM]
  rw [real_inner_comm, a, a, dotProduct_mulVec, ← mulVec_transpose, t, dotProduct_comm]

theorem act_rest (D : Mt r) (x : Ev r) : act (1 - D) x = x - act D x := by
  ext i; simp [act]

/-- The characteristic function of two independent Gaussian vectors. -/
theorem wave_pair {D : Mt r} (h0 : 0 ≤ D) (h1 : D ≤ 1) (α β : Ev r) :
    ∫ p : Ev r × Ev r, Complex.exp (((⟪p.1, α⟫ + ⟪p.2, β⟫ : ℝ) : ℂ) * Complex.I) ∂(gau D).prod (gau (1 - D)) = Complex.exp (-((quad α D + quad β (1 - D) : ℝ) : ℂ) / 2) := by
  have one {R : Mt r} (hR : 0 ≤ R) (v : Ev r) : ∫ g, Complex.exp (((⟪g, v⟫ : ℝ) : ℂ) * Complex.I) ∂gau R = Complex.exp (-((quad v R : ℝ) : ℂ) / 2) := by
    have c := charFun_multivariateGaussian (μ := (0 : Ev r)) (nonneg_iff_posSemidef.mp hR) v
    rw [charFun_apply] at c
    refine c.trans ?_
    congr 1
    rw [inner_zero_right]; push_cast [quad]; ring
  have e (p : Ev r × Ev r) : Complex.exp (((⟪p.1, α⟫ + ⟪p.2, β⟫ : ℝ) : ℂ) * Complex.I) = Complex.exp (((⟪p.1, α⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (((⟪p.2, β⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_prod_mul (fun g : Ev r => Complex.exp (((⟪g, α⟫ : ℝ) : ℂ) * Complex.I)) (fun g : Ev r => Complex.exp (((⟪g, β⟫ : ℝ) : ℂ) * Complex.I)), one h0, one (sub_nonneg.mpr h1), ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The residual of the regression on the sum is independent of the sum.** -/
theorem residual {D : Mt r} (h0 : 0 ≤ D) (h1 : D ≤ 1) (θ : Ev r) :
    IndepFun (fun p : Ev r × Ev r => ⟪θ, p.1⟫ - ⟪act D θ, p.1 + p.2⟫) (fun p => p.1 + p.2) ((gau D).prod (gau (1 - D))) := by
  have mX : Measurable fun p : Ev r × Ev r => ⟪θ, p.1⟫ - ⟪act D θ, p.1 + p.2⟫ := by fun_prop
  have mY : Measurable fun p : Ev r × Ev r => p.1 + p.2 := by fun_prop
  have hD := (nonneg_iff_posSemidef.mp h0).1
  rw [indepFun_iff_charFun_prod mX.aemeasurable mY.aemeasurable]
  intro t
  obtain ⟨⟨s, v⟩⟩ := t
  have mZ : Measurable fun p : Ev r × Ev r => (toLp 2 (⟪θ, p.1⟫ - ⟪act D θ, p.1 + p.2⟫, p.1 + p.2) : WithLp 2 (ℝ × Ev r)) := (WithLp.prod_continuous_toLp 2 ℝ (Ev r)).measurable.comp (mX.prodMk mY)
  rw [charFun_apply, charFun_apply, charFun_apply, integral_map mZ.aemeasurable (by fun_prop), integral_map mX.aemeasurable (by fun_prop), integral_map mY.aemeasurable (by fun_prop)]
  set w := act D θ with hw
  have a1 (p : Ev r × Ev r) : ⟪(toLp 2 (⟪θ, p.1⟫ - ⟪w, p.1 + p.2⟫, p.1 + p.2) : WithLp 2 (ℝ × Ev r)), toLp 2 (s, v)⟫ = ⟪p.1, s • (θ - w) + v⟫ + ⟪p.2, v - s • w⟫ := by
    rw [WithLp.prod_inner_apply]
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_right, RCLike.inner_apply, conj_trivial, real_inner_comm p.1, real_inner_comm p.2]
    ring
  have a2 (p : Ev r × Ev r) : ⟪⟪θ, p.1⟫ - ⟪w, p.1 + p.2⟫, s⟫ = ⟪p.1, s • (θ - w)⟫ + ⟪p.2, -(s • w)⟫ := by
    simp only [inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right, RCLike.inner_apply, conj_trivial, real_inner_comm p.1, real_inner_comm p.2]
    ring
  have a3 (p : Ev r × Ev r) : ⟪p.1 + p.2, v⟫ = ⟪p.1, v⟫ + ⟪p.2, v⟫ := inner_add_left _ _ _
  simp only [a1, a2, a3]
  rw [wave_pair h0 h1, wave_pair h0 h1, wave_pair h0 h1, ← Complex.exp_add]
  congr 1
  have key : quad (s • (θ - w) + v) D + quad (v - s • w) (1 - D) = (quad (s • (θ - w)) D + quad (-(s • w)) (1 - D)) + (quad v D + quad v (1 - D)) := by
    have q1 (x : Ev r) : quad x (1 - D) = ⟪x, x⟫ - ⟪x, act D x⟫ := by rw [quad_act, act_rest, inner_sub_right]
    simp only [q1]
    simp only [quad_act, map_add, map_sub, map_smul, map_neg, ← hw, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_neg_left, inner_neg_right, conj_trivial]
    have k1 : ⟪θ, act D v⟫ = ⟪v, w⟫ := by rw [← act_flip hD, real_inner_comm]
    have k2 : ⟪w, act D v⟫ = ⟪v, act D w⟫ := by rw [← act_flip hD, real_inner_comm]
    have k3 : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
    rw [k1, k2, k3]; ring
  rw [key]; push_cast; ring

/-- **Regression on the sum.** -/
theorem regress (h : Within δ f) {D : Mt r} (h0 : 0 ≤ D) (h1 : D ≤ 1) (θ : Ev r) :
    ∫ b, ⟪θ, b⟫ * ∫ c, f (b + c) ∂gau (1 - D) ∂gau D = ∫ y, ⟪act D θ, y⟫ * f y ∂gau (1 : Mt r) := by
  have hD := nonneg_iff_posSemidef.mp h0
  have hS := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
  have lin (v : Ev r) (R : Mt r) : Integrable (fun g : Ev r => ⟪v, g⟫) (gau R) := ray_int R v
  have i1 : Integrable (fun p : Ev r × Ev r => ⟪θ, p.1⟫) ((gau D).prod (gau (1 - D))) := (lin θ D).comp_fst _
  have i2 : Integrable (fun p : Ev r × Ev r => ⟪act D θ, p.1 + p.2⟫) ((gau D).prod (gau (1 - D))) := by
    simp only [inner_add_right]
    exact ((lin _ D).comp_fst _).add ((lin _ (1 - D)).comp_snd _)
  have mf : Measurable fun p : Ev r × Ev r => f (p.1 + p.2) := h.meas.comp (by fun_prop)
  have j {X : Ev r × Ev r → ℝ} (hX : Integrable X ((gau D).prod (gau (1 - D)))) : Integrable (fun p => X p * f (p.1 + p.2)) ((gau D).prod (gau (1 - D))) :=
    hX.mul_bdd (c := δ) mf.aestronglyMeasurable (Eventually.of_forall fun p => h.le _)
  have ind := (residual h0 h1 θ).comp (φ := id) (ψ := f) measurable_id h.meas
  have m0 : ∫ p : Ev r × Ev r, (⟪θ, p.1⟫ - ⟪act D θ, p.1 + p.2⟫) ∂(gau D).prod (gau (1 - D)) = 0 := by
    have z (v : Ev r) (R : Mt r) : ∫ g : Ev r, ⟪v, g⟫ ∂gau R = 0 := ray_mean _ v
    rw [integral_sub i1 i2]
    have l1 : ∫ p : Ev r × Ev r, ⟪θ, p.1⟫ ∂(gau D).prod (gau (1 - D)) = 0 := by
      rw [integral_fun_fst (fun g : Ev r => ⟪θ, g⟫), z θ D, smul_zero]
    have l2 : ∫ p : Ev r × Ev r, ⟪act D θ, p.1 + p.2⟫ ∂(gau D).prod (gau (1 - D)) = 0 := by
      simp only [inner_add_right]
      rw [integral_add ((lin _ D).comp_fst _) ((lin _ (1 - D)).comp_snd _), integral_fun_fst (fun g : Ev r => ⟪act D θ, g⟫), integral_fun_snd (fun g : Ev r => ⟪act D θ, g⟫), z _ D, z _ (1 - D)]
      simp
    rw [l1, l2, sub_zero]
  have k := ind.integral_fun_mul_eq_mul_integral (by fun_prop) (h.meas.comp (by fun_prop)).aestronglyMeasurable
  simp only [Function.comp_def, id] at k
  rw [m0, zero_mul] at k
  simp only [sub_mul] at k
  rw [integral_sub (j i1) (j i2), sub_eq_zero] at k
  have e1 : ∫ b, ⟪θ, b⟫ * ∫ c, f (b + c) ∂gau (1 - D) ∂gau D = ∫ p : Ev r × Ev r, ⟪θ, p.1⟫ * f (p.1 + p.2) ∂(gau D).prod (gau (1 - D)) := by
    rw [integral_prod _ (j i1)]
    exact integral_congr_ae (Eventually.of_forall fun b => (integral_const_mul _ _).symm)
  have mp : MeasurePreserving (fun p : Ev r × Ev r => p.1 + p.2) ((gau D).prod (gau (1 - D))) (gau 1) := by
    refine ⟨by fun_prop, ?_⟩
    have := gau_conv hD hS
    rw [add_sub_cancel] at this
    exact this
  have e2 : ∫ y, ⟪act D θ, y⟫ * f y ∂gau (1 : Mt r) = ∫ p : Ev r × Ev r, ⟪act D θ, p.1 + p.2⟫ * f (p.1 + p.2) ∂(gau D).prod (gau (1 - D)) := by
    have mg : Measurable fun y : Ev r => ⟪act D θ, y⟫ * f y := by have := h.meas; fun_prop
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mg.aestronglyMeasurable]
  rw [e1, k, e2]

/-- The Cauchy–Schwarz inequality for integrals. -/
theorem square_mul_le {E : Type*} [MeasurableSpace E] {μ : Measure E} {X Y : E → ℝ} (iX : Integrable (fun a => X a ^ 2) μ) (iY : Integrable (fun a => Y a ^ 2) μ) (iXY : Integrable (fun a => X a * Y a) μ) :
    (∫ a, X a * Y a ∂μ) ^ 2 ≤ (∫ a, X a ^ 2 ∂μ) * ∫ a, Y a ^ 2 ∂μ := by
  have p (t : ℝ) : 0 ≤ (∫ a, X a ^ 2 ∂μ) * (t * t) + (2 * ∫ a, X a * Y a ∂μ) * t + ∫ a, Y a ^ 2 ∂μ := by
    have n : 0 ≤ ∫ a, (t * X a + Y a) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
    have e (a) : (t * X a + Y a) ^ 2 = t * t * X a ^ 2 + 2 * t * (X a * Y a) + Y a ^ 2 := by ring
    simp only [e] at n
    have i1 : Integrable (fun a => t * t * X a ^ 2) μ := iX.const_mul _
    have i2 : Integrable (fun a => 2 * t * (X a * Y a)) μ := iXY.const_mul _
    have i3 : Integrable (fun a => t * t * X a ^ 2 + 2 * t * (X a * Y a)) μ := i1.add i2
    rw [integral_add i3 iY, integral_add i1 i2, integral_const_mul, integral_const_mul] at n
    linarith
  have := discrim_le_zero p
  rw [discrim] at this; nlinarith

/-- **An increment is at least the square of a linear pairing.** -/
theorem agree_linear (h : Within δ f) {D : Mt r} (h0 : 0 ≤ D) (h1 : D ≤ 1) (θ : Ev r) :
    (∫ y, ⟪act D θ, y⟫ * f y ∂gau (1 : Mt r)) ^ 2 ≤ quad θ D * (agree f D - agree f 0) := by
  have hD := nonneg_iff_posSemidef.mp h0
  have hS := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
  set u : Ev r → ℝ := fun b => ∫ c, f (b + c) ∂gau (1 - D) with hu
  have w : Within δ u := h.avg _
  set m := ∫ b, u b ∂gau D with hm
  have lin : Integrable (fun g : Ev r => ⟪θ, g⟫) (gau D) := ray_int D θ
  have sqi : Integrable (fun g : Ev r => ⟪θ, g⟫ ^ 2) (gau D) := by
    refine ((gau_moment (r := r) D 2).const_mul (‖θ‖ ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun g => ?_)
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have a0 : agree f 0 = m ^ 2 := by
    have s := shift_twice h hD hS 0
    rw [add_sub_cancel] at s
    simp only [zero_add] at s
    rw [agree, sub_zero, gau_zero, integral_dirac]
    simp only [zero_add]
    rw [← s]
  have iu : Integrable u (gau D) := w.int _
  have iu2 : Integrable (fun b => u b ^ 2) (gau D) := w.sq.int _
  have va : agree f D - agree f 0 = ∫ b, (u b - m) ^ 2 ∂gau D := by
    have e (b) : (u b - m) ^ 2 = u b ^ 2 - 2 * m * u b + m ^ 2 := by ring
    have i3 : Integrable (fun b => 2 * m * u b) (gau D) := iu.const_mul _
    have i4 : Integrable (fun b => u b ^ 2 - 2 * m * u b) (gau D) := iu2.sub i3
    simp only [e]
    rw [integral_add i4 (integrable_const _), integral_sub iu2 i3, integral_const_mul, ← hm, integral_const, probReal_univ, one_smul, a0]
    change ∫ b, u b ^ 2 ∂gau D - m ^ 2 = _
    ring
  have ip : Integrable (fun b => ⟪θ, b⟫ * u b) (gau D) := lin.mul_bdd (c := δ) w.meas.aestronglyMeasurable (Eventually.of_forall w.le)
  have pr : ∫ y, ⟪act D θ, y⟫ * f y ∂gau (1 : Mt r) = ∫ b, ⟪θ, b⟫ * (u b - m) ∂gau D := by
    rw [← regress h h0 h1 θ]
    simp only [mul_sub]
    rw [integral_sub ip (lin.mul_const m), integral_mul_const, ray_mean, zero_mul, sub_zero]
  have i5 : Integrable (fun b => (u b - m) ^ 2) (gau D) := ((iu2.sub (iu.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr (Eventually.of_forall fun b => by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have i6 : Integrable (fun b => ⟪θ, b⟫ * (u b - m)) (gau D) := (ip.sub (lin.mul_const m)).congr (Eventually.of_forall fun b => by simp only [Pi.sub_apply]; ring)
  have cs := square_mul_le sqi i5 i6
  rw [pr, va, quad, ← ray_sq h0]
  exact cs
end GaussianCenters
#print axioms GaussianCenters.agree_linear
