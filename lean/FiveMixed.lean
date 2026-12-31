import FiveReg
import FiveList
/-! **Mixed differences of the agreement** are nonnegative: more shared information makes further information worth more. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {δ : ℝ} {f : Ev r → ℝ}

/-- The square of a mean is at most the mean square. -/
theorem mean_square {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} (m : Measurable g) {B : ℝ} (hB : ∀ a, |g a| ≤ B) : (∫ a, g a ∂μ) ^ 2 ≤ ∫ a, g a ^ 2 ∂μ := by
  have i1 : Integrable g μ := Integrable.of_bound m.aestronglyMeasurable B (Eventually.of_forall hB)
  have i2 : Integrable (fun a => g a ^ 2) μ := Integrable.of_bound (m.pow_const 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun a => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB a) 2)
  set t := ∫ a, g a ∂μ with ht
  have p : 0 ≤ ∫ a, (g a - t) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  have e (a) : (g a - t) ^ 2 = g a ^ 2 - 2 * t * g a + t ^ 2 := by ring
  have q : ∫ a, (g a - t) ^ 2 ∂μ = ∫ a, g a ^ 2 ∂μ - 2 * t * t + t ^ 2 := by
    have i3 : Integrable (fun a => 2 * t * g a) μ := i1.const_mul _
    have i4 : Integrable (fun a => g a ^ 2 - 2 * t * g a) μ := i2.sub i3
    simp only [e]
    rw [integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul, ← ht, integral_const, probReal_univ, one_smul]
  nlinarith

theorem sure_int {G : Type*} [MeasurableSpace G] {ρ : Measure G} [IsProbabilityMeasure ρ] {g : G → ℝ} (h : Measurable g) (M : ℝ) (k : ∀ x, |g x| ≤ M) : Integrable g ρ := Integrable.of_bound h.aestronglyMeasurable M (Eventually.of_forall k)

theorem mean_abs {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ} {B : ℝ} (hB : ∀ a, |g a| ≤ B) : |∫ a, g a ∂μ| ≤ B := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun x => (Real.norm_eq_abs (g x)).trans_le (hB x))

/-- **The interaction of two independent variables has a nonnegative square.** -/
theorem anova {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ : E → F → ℝ} (m : Measurable (Function.uncurry φ)) {B : ℝ} (hB : ∀ a b, |φ a b| ≤ B) :
    ∫ a, (∫ b, φ a b ∂ν) ^ 2 ∂μ + ∫ b, (∫ a, φ a b ∂μ) ^ 2 ∂ν ≤ ∫ a, ∫ b, φ a b ^ 2 ∂ν ∂μ + (∫ a, ∫ b, φ a b ∂ν ∂μ) ^ 2 := by
  have mb (a) : Measurable (φ a) := m.comp measurable_prodMk_left
  have ma (b) : Measurable fun a => φ a b := m.comp measurable_prodMk_right
  have m' : Measurable (Function.uncurry fun b a => φ a b) := m.comp measurable_swap
  have mp : Measurable fun a => ∫ b, φ a b ∂ν := (m.stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have mq : Measurable fun b => ∫ a, φ a b ∂μ := (m'.stronglyMeasurable.integral_prod_right (ν := μ)).measurable
  have pb (a) : |∫ b, φ a b ∂ν| ≤ B := mean_abs (hB a)
  have qb (b) : |∫ a, φ a b ∂μ| ≤ B := mean_abs fun a => hB a b
  have sb {x : ℝ} (h : |x| ≤ B) : |x ^ 2| ≤ B ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  set p := fun a => ∫ b, φ a b ∂ν with hp
  set q := fun b => ∫ a, φ a b ∂μ with hq
  set t := ∫ a, p a ∂μ with ht
  have mm : ∫ b, q b ∂ν = t := (integral_integral_swap (f := φ) (Integrable.of_bound m.aestronglyMeasurable B (Eventually.of_forall fun x => hB x.1 x.2))).symm
  -- the square of the residual
  let ρ : E → F → ℝ := fun a b => φ a b - q b
  have mρ : Measurable (Function.uncurry ρ) := m.sub (mq.comp measurable_snd)
  have ρb (a b) : |ρ a b| ≤ 2 * B := (abs_sub _ _).trans (by linarith [hB a b, qb b])
  have ρ2 (a b) : |ρ a b ^ 2| ≤ (2 * B) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (ρb a b) 2
  have row (a) : (p a - t) ^ 2 ≤ ∫ b, ρ a b ^ 2 ∂ν := by
    have mr : Measurable (ρ a) := mρ.comp measurable_prodMk_left
    have e : ∫ b, ρ a b ∂ν = p a - t := by
      rw [← mm]; exact integral_sub (sure_int (mb a) B (hB a)) (sure_int mq B qb)
    have j := mean_square (μ := ν) (g := ρ a) mr (ρb a)
    rw [e] at j; exact j
  have col (b) : ∫ a, ρ a b ^ 2 ∂μ = ∫ a, φ a b ^ 2 ∂μ - q b ^ 2 := by
    have i1 : Integrable (fun a => φ a b ^ 2) μ := sure_int ((ma b).pow_const 2) (B ^ 2) fun a => sb (hB a b)
    have i2 : Integrable (fun a => φ a b) μ := sure_int (ma b) B fun a => hB a b
    have e (a) : ρ a b ^ 2 = φ a b ^ 2 - 2 * q b * φ a b + q b ^ 2 := by simp only [ρ]; ring
    have i3 : Integrable (fun a => 2 * q b * φ a b) μ := i2.const_mul _
    have i4 : Integrable (fun a => φ a b ^ 2 - 2 * q b * φ a b) μ := i1.sub i3
    simp only [e]
    rw [integral_add i4 (integrable_const _), integral_sub i1 i3, integral_const_mul]
    have : ∫ a, φ a b ∂μ = q b := rfl
    rw [this, integral_const, probReal_univ, one_smul]; ring
  have mr2 : Measurable fun a => ∫ b, ρ a b ^ 2 ∂ν := ((mρ.pow_const 2).stronglyMeasurable.integral_prod_right (ν := ν)).measurable
  have low : ∫ a, (p a - t) ^ 2 ∂μ ≤ ∫ a, ∫ b, ρ a b ^ 2 ∂ν ∂μ := by
    refine integral_mono (sure_int ((mp.sub_const t).pow_const 2) ((B + |t|) ^ 2) fun a => ?_) (sure_int mr2 ((2 * B) ^ 2) fun a => ?_) row
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [pb a])) 2
    · simpa using norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall fun x => (Real.norm_eq_abs (ρ a x ^ 2)).trans_le (ρ2 a x))
  have l1 : ∫ a, (p a - t) ^ 2 ∂μ = ∫ a, p a ^ 2 ∂μ - t ^ 2 := by
    have i1 : Integrable (fun a => p a ^ 2) μ := sure_int (mp.pow_const 2) (B ^ 2) fun a => sb (pb a)
    have i2 : Integrable p μ := sure_int mp B pb
    have e (a) : (p a - t) ^ 2 = p a ^ 2 - 2 * t * p a + t ^ 2 := by ring
    have i3 : Integrable (fun a => 2 * t * p a) μ := i2.const_mul _
    have i4 : Integrable (fun a => p a ^ 2 - 2 * t * p a) μ := i1.sub i3
    simp only [e]
    rw [integral_add i4 (integrable_const _), integral_sub i1 i3, integral_const_mul, ← ht, integral_const, probReal_univ, one_smul]; ring
  have l2 : ∫ a, ∫ b, ρ a b ^ 2 ∂ν ∂μ = ∫ a, ∫ b, φ a b ^ 2 ∂ν ∂μ - ∫ b, q b ^ 2 ∂ν := by
    rw [integral_integral_swap (f := fun a b => ρ a b ^ 2) (Integrable.of_bound (mρ.pow_const 2).aestronglyMeasurable ((2 * B) ^ 2) (Eventually.of_forall fun x => ρ2 x.1 x.2)),
      integral_integral_swap (f := fun a b => φ a b ^ 2) (Integrable.of_bound (m.pow_const 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun x => sb (hB x.1 x.2)))]
    simp only [col]
    refine integral_sub (sure_int ((m'.pow_const 2).stronglyMeasurable.integral_prod_right (ν := μ)).measurable (B ^ 2) fun b => ?_) (sure_int (mq.pow_const 2) (B ^ 2) fun b => sb (qb b))
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (Eventually.of_forall fun x => (Real.norm_eq_abs (φ x b ^ 2)).trans_le (sb (hB x b)))
  rw [l1, l2] at low
  linarith

/-- **Mixed differences are nonnegative.** -/
theorem agree_mixed (h : Within δ f) {R A B : Mt r} (hR : R.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef) (h1 : R + A + B ≤ 1) :
    agree f (R + A) + agree f (R + B) ≤ agree f R + agree f (R + A + B) := by
  have hZ : (1 - (R + A + B)).PosSemidef := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
  set u : Ev r → ℝ := fun y => ∫ g, f (y + g) ∂gau (1 - (R + A + B)) with hu
  have w : Within δ u := h.avg _
  have e0 : agree f (R + A + B) = ∫ x, ∫ a, ∫ b, u (x + a + b) ^ 2 ∂gau B ∂gau A ∂gau R := by
    have s1 := shift_twice (w.sq) (hR.add hA) hB 0
    have mi := (w.sq.avg (gau B))
    have s2 := shift_twice mi hR hA 0
    simp only [zero_add] at s1 s2
    rw [agree]; exact s1.symm.trans s2.symm
  have a1 (y) : ∫ g, f (y + g) ∂gau (1 - (R + A)) = ∫ b, u (y + b) ∂gau B := by
    have := shift_twice h hB hZ y
    rw [show B + (1 - (R + A + B)) = 1 - (R + A) by abel] at this; exact this.symm
  have a2 (y) : ∫ g, f (y + g) ∂gau (1 - (R + B)) = ∫ b, u (y + b) ∂gau A := by
    have := shift_twice h hA hZ y
    rw [show A + (1 - (R + A + B)) = 1 - (R + B) by abel] at this; exact this.symm
  have a3 (y) : ∫ g, f (y + g) ∂gau (1 - R) = ∫ a, ∫ b, u (y + a + b) ∂gau B ∂gau A := by
    have := shift_twice h (hA.add hB) hZ y
    rw [show A + B + (1 - (R + A + B)) = 1 - R by abel] at this
    rw [← this]; exact (shift_twice w hA hB y).symm
  have e1 : agree f (R + A) = ∫ x, ∫ a, (∫ b, u (x + a + b) ∂gau B) ^ 2 ∂gau A ∂gau R := by
    have s := shift_twice ((w.avg (gau B)).sq) hR hA 0
    simp only [zero_add] at s
    simp only [agree, a1]; exact s.symm
  have e2 : agree f (R + B) = ∫ x, ∫ b, (∫ a, u (x + a + b) ∂gau A) ^ 2 ∂gau B ∂gau R := by
    have s := shift_twice ((w.avg (gau A)).sq) hR hB 0
    simp only [zero_add] at s
    simp only [agree, a2, ← s]
    refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun b => ?_))
    simp only [add_right_comm x b]
  have e3 : agree f R = ∫ x, (∫ a, ∫ b, u (x + a + b) ∂gau B ∂gau A) ^ 2 ∂gau R := by simp only [agree, a3]
  -- integrability in the first variable
  have i0 : Integrable (fun x => ∫ a, ∫ b, u (x + a + b) ^ 2 ∂gau B ∂gau A) (gau R) := ((w.sq.avg (gau B)).avg (gau A)).int _
  have i1 : Integrable (fun x => ∫ a, (∫ b, u (x + a + b) ∂gau B) ^ 2 ∂gau A) (gau R) := (((w.avg (gau B)).sq).avg (gau A)).int _
  have i2 : Integrable (fun x => ∫ b, (∫ a, u (x + a + b) ∂gau A) ^ 2 ∂gau B) (gau R) := by
    have := (((w.avg (gau A)).sq).avg (gau B)).int (gau R)
    refine this.congr (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun b => ?_))
    simp only [add_right_comm x b]
  have i3 : Integrable (fun x => (∫ a, ∫ b, u (x + a + b) ∂gau B ∂gau A) ^ 2) (gau R) := (((w.avg (gau B)).avg (gau A)).sq).int _
  rw [e0, e1, e2, e3, ← integral_add i1 i2, ← integral_add i3 i0]
  refine integral_mono (i1.add i2) (i3.add i0) fun x => ?_
  have m : Measurable (Function.uncurry fun a b : Ev r => u (x + a + b)) := w.meas.comp (by fun_prop)
  have := anova (μ := gau A) (ν := gau B) m fun a b => w.le _
  change _ + _ ≤ _ + _
  linarith

/-- An increment counts at least as much as it does alone. -/
theorem agree_base (h : Within δ f) {R D : Mt r} (hR : R.PosSemidef) (hD : D.PosSemidef) (h1 : R + D ≤ 1) :
    agree f D - agree f 0 ≤ agree f (R + D) - agree f R := by
  have := agree_mixed h PosSemidef.zero hR hD (by rwa [zero_add])
  rw [zero_add, zero_add] at this; linarith

/-- A larger base makes an increment larger. -/
theorem agree_shift (h : Within δ f) {R R' D : Mt r} (hR : 0 ≤ R) (hRR : R ≤ R') (hD : 0 ≤ D) (h1 : R' + D ≤ 1) :
    agree f (R + D) - agree f R ≤ agree f (R' + D) - agree f R' := by
  have := agree_mixed h (nonneg_iff_posSemidef.mp hR) (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hRR)) (nonneg_iff_posSemidef.mp hD) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at this; linarith
end GaussianCenters
#print axioms GaussianCenters.agree_mixed
