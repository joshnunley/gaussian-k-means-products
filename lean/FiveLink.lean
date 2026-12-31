import FivePower
import FiveTop
import FiveScalar
import FivePress
/-! **The scalar curve of a Lipschitz function** is a power series. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {s : ℝ} {f : Ev r → ℝ} {C L : ℝ}

theorem char_gauss (a : Fin r → ℝ) : ∫ x, Complex.exp ((x ⬝ᵥ a : ℝ) * Complex.I) ∂gauss (Fin r) = Complex.exp (-((a ⬝ᵥ a : ℝ) : ℂ) / 2) := Access.Exposure.char_gv a

/-- Two normal vectors with a common part. -/
def share (s : ℝ) (p : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ)) : (Fin r → ℝ) × (Fin r → ℝ) := (√s • p.1 + √(1 - s) • p.2.1, √s • p.1 + √(1 - s) • p.2.2)
/-- A normal vector and a correlated one. -/
def follow (s : ℝ) (p : (Fin r → ℝ) × (Fin r → ℝ)) : (Fin r → ℝ) × (Fin r → ℝ) := (p.1, s • p.1 + √(1 - s ^ 2) • p.2)

theorem share_cont (s : ℝ) : Continuous (share (r := r) s) := by unfold share; fun_prop
theorem follow_cont (s : ℝ) : Continuous (follow (r := r) s) := by unfold follow; fun_prop

theorem pair_law (h0 : 0 ≤ s) (h1 : s ≤ 1) : ((gauss (Fin r)).prod ((gauss (Fin r)).prod (gauss (Fin r)))).map (share s) = ((gauss (Fin r)).prod (gauss (Fin r))).map (follow s) := by
  have p1 := Measure.isProbabilityMeasure_map (μ := (gauss (Fin r)).prod ((gauss (Fin r)).prod (gauss (Fin r)))) (share_cont s).measurable.aemeasurable
  have p2 := Measure.isProbabilityMeasure_map (μ := (gauss (Fin r)).prod (gauss (Fin r))) (follow_cont s).measurable.aemeasurable
  refine Measure.ext_of_charFunDual (funext fun T => ?_)
  let t (i : Fin r) : ℝ := T (Pi.single i 1, 0)
  let u (i : Fin r) : ℝ := T (0, Pi.single i 1)
  have hT (x y : Fin r → ℝ) : T (x, y) = x ⬝ᵥ t + y ⬝ᵥ u := by
    have e : (x, y) = ∑ i, x i • ((Pi.single i 1, 0) : (Fin r → ℝ) × (Fin r → ℝ)) + ∑ i, y i • ((0, Pi.single i 1) : (Fin r → ℝ) × (Fin r → ℝ)) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]; rfl
  rw [charFunDual_apply, charFunDual_apply, integral_map (share_cont s).measurable.aemeasurable (by fun_prop), integral_map (follow_cont s).measurable.aemeasurable (by fun_prop)]
  have a1 (p : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ)) : Complex.exp (T (share s p) * Complex.I) = Complex.exp ((p.1 ⬝ᵥ (√s • (t + u)) : ℝ) * Complex.I) * (Complex.exp ((p.2.1 ⬝ᵥ (√(1 - s) • t) : ℝ) * Complex.I) * Complex.exp ((p.2.2 ⬝ᵥ (√(1 - s) • u) : ℝ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, share, hT]
    congr 1
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul]
    push_cast; ring
  have a2 (p : (Fin r → ℝ) × (Fin r → ℝ)) : Complex.exp (T (follow s p) * Complex.I) = Complex.exp ((p.1 ⬝ᵥ (t + s • u) : ℝ) * Complex.I) * Complex.exp ((p.2 ⬝ᵥ (√(1 - s ^ 2) • u) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, follow, hT]
    congr 1
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul]
    push_cast; ring
  simp only [a1, a2]
  rw [integral_prod_mul (fun x : Fin r → ℝ => Complex.exp ((x ⬝ᵥ (√s • (t + u)) : ℝ) * Complex.I)) (fun p : (Fin r → ℝ) × (Fin r → ℝ) => Complex.exp ((p.1 ⬝ᵥ (√(1 - s) • t) : ℝ) * Complex.I) * Complex.exp ((p.2 ⬝ᵥ (√(1 - s) • u) : ℝ) * Complex.I)),
    integral_prod_mul (fun x : Fin r → ℝ => Complex.exp ((x ⬝ᵥ (√(1 - s) • t) : ℝ) * Complex.I)) (fun x : Fin r → ℝ => Complex.exp ((x ⬝ᵥ (√(1 - s) • u) : ℝ) * Complex.I)),
    integral_prod_mul (fun x : Fin r → ℝ => Complex.exp ((x ⬝ᵥ (t + s • u) : ℝ) * Complex.I)) (fun x : Fin r → ℝ => Complex.exp ((x ⬝ᵥ (√(1 - s ^ 2) • u) : ℝ) * Complex.I)),
    char_gauss, char_gauss, char_gauss, char_gauss, char_gauss, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have q1 := Real.mul_self_sqrt h0
  have q2 := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  have q3 := Real.mul_self_sqrt (show 0 ≤ 1 - s ^ 2 by nlinarith)
  have c := dotProduct_comm u t
  have key : √s • (t + u) ⬝ᵥ √s • (t + u) + (√(1 - s) • t ⬝ᵥ √(1 - s) • t + √(1 - s) • u ⬝ᵥ √(1 - s) • u) = (t + s • u) ⬝ᵥ (t + s • u) + √(1 - s ^ 2) • u ⬝ᵥ √(1 - s ^ 2) • u := by
    simp only [add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul, ← mul_assoc, q2, q3, c]
    linear_combination (t ⬝ᵥ t + 2 * t ⬝ᵥ u + u ⬝ᵥ u) * q1
  have key' := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at key' ⊢
  linear_combination (-1 / 2 : ℂ) * key'

theorem gau_root (h0 : 0 ≤ s) : gau (s • (1 : Mt r)) = (gauss (Fin r)).map fun x => (toLp 2 (√s • x) : Ev r) := by
  have e : gau (1 : Mt r) = (gauss (Fin r)).map (toLp 2) := by rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one]
  have g := gau_map (r := r) PosSemidef.one (T := √s • (1 : Mt r)) (scalar_herm _)
  have k : √s • (1 : Mt r) * 1 * √s • (1 : Mt r) = s • 1 := by rw [mul_one, smul_mul_smul_comm, mul_one, Real.mul_self_sqrt h0]
  have a : act (√s • (1 : Mt r)) = fun x : Ev r => √s • x := by
    funext x; ext i
    simp [act]
  rw [k, a, e, Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable] at g
  rw [← g]; rfl

theorem mild_flat (h : Mild C f) : Slow (2 * C) fun x : Fin r → ℝ => f (toLp 2 x) where
  meas := h.meas.comp (PiLp.continuous_toLp 2 _).measurable
  le x := by
    refine (h.le _).trans ?_
    have e : ‖(toLp 2 x : Ev r)‖ ^ 2 = len x := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [← e, mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖(toLp 2 x : Ev r)‖ - 1)]) h.pos

/-- The agreement as the mean of a product of correlated values. -/
theorem agree_corr (h : Mild C f) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    agree f (s • 1) = ∫ x : Fin r → ℝ, f (toLp 2 x) * ∫ z : Fin r → ℝ, f (toLp 2 fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) ∂gauss (Fin r) := by
  set γ := gauss (Fin r)
  have mt : Measurable (toLp 2 : (Fin r → ℝ) → Ev r) := (PiLp.continuous_toLp 2 _).measurable
  have mf := h.meas
  have r1 : (1 : Mt r) - s • 1 = (1 - s) • 1 := by rw [sub_smul, one_smul]
  have C0 := h.pos
  -- a dominating function of both vectors
  have nn (a b : ℝ) (x y : Fin r → ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |f (toLp 2 (a • x + b • y))| ≤ C * ((‖(toLp 2 x : Ev r)‖ + 1) * (‖(toLp 2 y : Ev r)‖ + 1)) := by
    refine (h.le _).trans (mul_le_mul_of_nonneg_left ?_ C0)
    have e : (toLp 2 (a • x + b • y) : Ev r) = a • toLp 2 x + b • toLp 2 y := rfl
    have q : ‖(toLp 2 (a • x + b • y) : Ev r)‖ ≤ ‖(toLp 2 x : Ev r)‖ + ‖(toLp 2 y : Ev r)‖ := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
      · exact mul_le_of_le_one_left (norm_nonneg _) ha
      · exact mul_le_of_le_one_left (norm_nonneg _) hb
    nlinarith [norm_nonneg (toLp 2 x : Ev r), norm_nonneg (toLp 2 y : Ev r)]
  have b1 : |√s| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr h1
  have b2 : |√(1 - s)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (by linarith)
  have b3 : |√(1 - s ^ 2)| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr (by nlinarith)
  have b4 : |s| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have w (k : ℕ) : Integrable (fun x : Fin r → ℝ => (‖(toLp 2 x : Ev r)‖ + 1) ^ k) γ := by simpa using gauss_exp 0 k r
  have w1 : Integrable (fun x : Fin r → ℝ => ‖(toLp 2 x : Ev r)‖ + 1) γ := by simpa using w 1
  -- the product of two values
  let g : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun p => f (toLp 2 p.1) * f (toLp 2 p.2)
  have mg : Measurable g := (mf.comp (mt.comp measurable_fst)).mul (mf.comp (mt.comp measurable_snd))
  have i1 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) × (Fin r → ℝ) => g (share s p)) (γ.prod (γ.prod γ)) := by
    refine (((w 2).mul_prod (w1.mul_prod w1)).const_mul (C * C)).mono' (mg.comp (share_cont s).measurable).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [g, share, Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul (nn _ _ p.1 p.2.1 b1 b2) (nn _ _ p.1 p.2.2 b1 b2) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have i2 : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => g (follow s p)) (γ.prod γ) := by
    have := (integrable_map_measure mg.aestronglyMeasurable (follow_cont s).measurable.aemeasurable).mp (by
      rw [← pair_law h0 h1]; exact (integrable_map_measure mg.aestronglyMeasurable (share_cont s).measurable.aemeasurable).mpr i1)
    exact this
  have key : ∫ p, g (share s p) ∂γ.prod (γ.prod γ) = ∫ p, g (follow s p) ∂γ.prod γ := by
    rw [← integral_map (share_cont s).measurable.aemeasurable mg.aestronglyMeasurable, pair_law h0 h1, integral_map (follow_cont s).measurable.aemeasurable mg.aestronglyMeasurable]
  rw [integral_prod _ i1, integral_prod _ i2] at key
  have right (x : Fin r → ℝ) : ∫ z, g (follow s (x, z)) ∂γ = f (toLp 2 x) * ∫ z : Fin r → ℝ, f (toLp 2 fun i => s * x i + √(1 - s ^ 2) * z i) ∂γ := by
    simp only [g, follow]; rw [integral_const_mul]; rfl
  simp only [right] at key
  have m1 : Measurable fun x : Fin r → ℝ => (toLp 2 (√s • x) : Ev r) := by fun_prop
  have m2 : Measurable fun x : Fin r → ℝ => (toLp 2 (√(1 - s) • x) : Ev r) := by fun_prop
  have inner (u : Ev r) : ∫ v, f (u + v) ∂gau ((1 - s) • (1 : Mt r)) = ∫ y : Fin r → ℝ, f (u + toLp 2 (√(1 - s) • y)) ∂γ := by
    rw [gau_root (by linarith)]
    exact integral_map m2.aemeasurable (mf.comp (measurable_const_add u)).aestronglyMeasurable
  have mo : Measurable fun u : Ev r => (∫ y : Fin r → ℝ, f (u + toLp 2 (√(1 - s) • y)) ∂γ) ^ 2 := by
    have : Measurable fun p : Ev r × (Fin r → ℝ) => f (p.1 + toLp 2 (√(1 - s) • p.2)) := mf.comp (measurable_fst.add (m2.comp measurable_snd))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := γ)).measurable.pow_const 2
  have outer (φ : Ev r → ℝ) (mφ : Measurable φ) : ∫ u, φ u ∂gau (s • (1 : Mt r)) = ∫ x : Fin r → ℝ, φ (toLp 2 (√s • x)) ∂γ := by
    rw [gau_root h0]
    exact integral_map m1.aemeasurable mφ.aestronglyMeasurable
  rw [← key, agree, r1]
  simp only [inner]
  rw [outer _ mo]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [g, share]
  rw [integral_prod_mul (fun y : Fin r → ℝ => f (toLp 2 (√s • x + √(1 - s) • y))) (fun y : Fin r → ℝ => f (toLp 2 (√s • x + √(1 - s) • y))), ← sq]
  rfl

/-- The agreement on scalars as a power series, below one. -/
theorem agree_series (h : Mild C f) (h0 : 0 ≤ s) (h1 : s < 1) : HasSum (fun m : ℕ => coef (fun x : Fin r → ℝ => f (toLp 2 x)) m * s ^ m) (agree f (s • 1)) := by
  rw [agree_corr h h0 h1.le]
  simpa only [mul_comm] using corr_series (mild_flat h) h0 h1
end GaussianCenters
#print axioms GaussianCenters.agree_series
