import FiveHerm
/-! **The power series** of the mean of a product of correlated normal vectors. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r m : ℕ} {s : ℝ} {f : (Fin r → ℝ) → ℝ} {C : ℝ}

/-- The Hermite moment of a word. -/
def moment (f : (Fin r → ℝ) → ℝ) (I : Fin m → Fin r) : ℂ := ∫ p, (f p.1 : ℂ) * ∏ j, cx p (I j) ∂twin r

/-- The coefficients of the power series. -/
def coef (f : (Fin r → ℝ) → ℝ) (m : ℕ) : ℝ := (m.factorial : ℝ)⁻¹ * ∑ I : Fin m → Fin r, (moment f I).re ^ 2

theorem coef_nonneg (f : (Fin r → ℝ) → ℝ) (m : ℕ) : 0 ≤ coef f m := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem word_meas (I : Fin m → Fin r) : Measurable fun p : (Fin r → ℝ) × (Fin r → ℝ) => ∏ j, cx p (I j) := Finset.measurable_fun_prod _ fun j _ => cx_meas (I j)

theorem word_int (h : Slow C f) (I : Fin m → Fin r) : Integrable (fun p => (f p.1 : ℂ) * ∏ j, cx p (I j)) (twin r) := by
  refine ((h.weight (show (1/4:ℝ) < 1 / 2 by norm_num)).const_mul (m.factorial * 4 ^ m * Real.exp (1 / 4))).mono' ((Complex.measurable_ofReal.comp (h.meas.comp measurable_fst)).mul (word_meas I)).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have c := len2_nonneg p
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
  have a : ∏ j, ‖cx p (I j)‖ ≤ (1 + len2 p) ^ m := by
    refine (Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => cx_le p (I j)).trans_eq ?_
    simp
  have b := Real.pow_div_factorial_le_exp (1 / 4 * (1 + len2 p)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at b
  have e : (1 + len2 p) ^ m ≤ m.factorial * 4 ^ m * Real.exp (1 / 4) * Real.exp (1 / 4 * len2 p) := by
    have q : (1 + len2 p) ^ m = 4 ^ m * ((1 / 4) ^ m * (1 + len2 p) ^ m) := by rw [← mul_assoc, ← mul_pow]; norm_num
    rw [q]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_
    rw [mul_add, Real.exp_add]; ring_nf
  calc _ ≤ |f p.1| * (m.factorial * 4 ^ m * Real.exp (1 / 4) * Real.exp (1 / 4 * len2 p)) := mul_le_mul_of_nonneg_left (a.trans e) (abs_nonneg _)
    _ = _ := by ring

theorem neg_law : MeasurePreserving (fun w : Fin r → ℝ => -w) (gauss (Fin r)) (gauss (Fin r)) := by
  have one : MeasurePreserving (fun w : ℝ => -w) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi _ _ fun _ => one

/-- The moments are real. -/
theorem moment_real (f : (Fin r → ℝ) → ℝ) (I : Fin m → Fin r) : moment f I = ((moment f I).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  have e := ((MeasurePreserving.id (gauss (Fin r))).prod (neg_law (r := r)))
  have k : MeasurableEmbedding (Prod.map id fun w : Fin r → ℝ => -w : (Fin r → ℝ) × (Fin r → ℝ) → _) := MeasurableEmbedding.id.prodMap (MeasurableEquiv.neg _).measurableEmbedding
  rw [moment, ← integral_conj, ← e.integral_comp k]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [map_mul, map_prod, Complex.conj_ofReal, Prod.map_fst, id]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [cx]

/-- The integrand of one coefficient. -/
def term (f : (Fin r → ℝ) → ℝ) (m : ℕ) (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : ℂ := (f p.1.1 : ℂ) * f p.2.1 * bil p.1 p.2 ^ m

theorem term_meas (h : Slow C f) (m : ℕ) : Measurable (term f m) :=
  ((Complex.measurable_ofReal.comp (h.meas.comp measurable_fst.fst)).mul (Complex.measurable_ofReal.comp (h.meas.comp measurable_snd.fst))).mul (bil_meas.pow_const m)

theorem term_words (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) :
    term f m p = ∑ I : Fin m → Fin r, ((f p.1.1 : ℂ) * ∏ j, cx p.1 (I j)) * ((f p.2.1 : ℂ) * ∏ j, cx p.2 (I j)) := by
  rw [term, bil, Fintype.sum_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_mul_distrib]; ring

/-- The integral of one coefficient. -/
theorem term_int (h : Slow C f) (m : ℕ) : ∫ p, term f m p ∂(twin r).prod (twin r) = (m.factorial * coef f m : ℝ) := by
  simp only [term_words]
  rw [integral_finsetSum _ fun I _ => (word_int h I).mul_prod (word_int h I)]
  have k (I : Fin m → Fin r) := integral_prod_mul (μ := twin r) (ν := twin r) (fun p => (f p.1 : ℂ) * ∏ j, cx p (I j)) (fun p => (f p.1 : ℂ) * ∏ j, cx p (I j))
  simp only [k]
  have k2 (I : Fin m → Fin r) : (∫ p, (f p.1 : ℂ) * ∏ j, cx p (I j) ∂twin r) * (∫ p, (f p.1 : ℂ) * ∏ j, cx p (I j) ∂twin r) = (((moment f I).re ^ 2 : ℝ) : ℂ) := by
    change moment f I * moment f I = _
    rw [moment_real]; push_cast; rw [sq, Complex.ofReal_re]
  simp only [k2]
  rw [coef, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Complex.ofReal_sum]

/-- The kernel. -/
def kern (f : (Fin r → ℝ) → ℝ) (s : ℝ) (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : ℂ := (f p.1.1 : ℂ) * f p.2.1 * Complex.exp (s * bil p.1 p.2)

/-- The dominating function. -/
def roof (f : (Fin r → ℝ) → ℝ) (s : ℝ) (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : ℝ := (|f p.1.1| * Real.exp (s / 2 * len2 p.1)) * (|f p.2.1| * Real.exp (s / 2 * len2 p.2))

theorem roof_eq (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : roof f s p = |f p.1.1| * |f p.2.1| * Real.exp (s * ((len2 p.1 + len2 p.2) / 2)) := by
  have : s * ((len2 p.1 + len2 p.2) / 2) = s / 2 * len2 p.1 + s / 2 * len2 p.2 := by ring
  rw [this, Real.exp_add, roof]; ring

theorem kern_meas (h : Slow C f) (s : ℝ) : Measurable (kern f s) :=
  ((Complex.measurable_ofReal.comp (h.meas.comp measurable_fst.fst)).mul (Complex.measurable_ofReal.comp (h.meas.comp measurable_snd.fst))).mul (Complex.measurable_exp.comp (bil_meas.const_mul _))

theorem kern_le (h0 : 0 ≤ s) (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : ‖kern f s p‖ ≤ roof f s p := by
  rw [roof_eq, kern, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)) (by positivity)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_left (bil_le _ _) h0

theorem roof_int (h : Slow C f) (h1 : s < 1) : Integrable (roof f s) ((twin r).prod (twin r)) := (h.weight (by linarith)).mul_prod (h.weight (by linarith))

/-- **The series of the kernel.** -/
theorem kern_sum (h : Slow C f) (h0 : 0 ≤ s) (h1 : s < 1) : HasSum (fun m : ℕ => s ^ m * coef f m) (∫ p, kern f s p ∂(twin r).prod (twin r)).re := by
  let t (m : ℕ) (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : ℂ := ((s ^ m / m.factorial : ℝ) : ℂ) * term f m p
  let B (m : ℕ) (p : ((Fin r → ℝ) × (Fin r → ℝ)) × ((Fin r → ℝ) × (Fin r → ℝ))) : ℝ := |f p.1.1| * |f p.2.1| * ((s * ((len2 p.1 + len2 p.2) / 2)) ^ m / m.factorial)
  have sB (p) : HasSum (fun m => B m p) (roof f s p) := by
    rw [roof_eq, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (s * ((len2 p.1 + len2 p.2) / 2))).mul_left _
  have key := hasSum_integral_of_dominated_convergence (μ := (twin r).prod (twin r)) (F := t) (f := kern f s) B
    (fun m => ((term_meas h m).const_mul _).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun p => by
      have l := mul_nonneg h0 (norm_nonneg (bil p.1 p.2))
      simp only [t, B, term]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
      have := pow_le_pow_left₀ (norm_nonneg _) (bil_le p.1 p.2) m
      calc _ = |f p.1.1| * |f p.2.1| * (s ^ m * ‖bil p.1 p.2‖ ^ m / m.factorial) := by ring
        _ ≤ _ := by gcongr)
    (Eventually.of_forall fun p => (sB p).summable)
    ((roof_int h h1).congr (Eventually.of_forall fun p => (sB p).tsum_eq.symm))
    (Eventually.of_forall fun p => by
      have := (NormedSpace.expSeries_div_hasSum_exp ((s:ℂ) * bil p.1 p.2)).mul_left ((f p.1.1 : ℂ) * f p.2.1)
      rw [← Complex.exp_eq_exp_ℂ] at this
      refine this.congr_fun fun m => ?_
      simp only [t, term]
      push_cast
      rw [mul_pow]; ring)
  have e (m : ℕ) : ∫ p, t m p ∂(twin r).prod (twin r) = ((s ^ m * coef f m : ℝ) : ℂ) := by
    simp only [t]
    rw [integral_const_mul, term_int h, ← Complex.ofReal_mul]
    congr 1
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simp only [e] at key
  have := Complex.hasSum_re key
  simpa only [Complex.ofReal_re] using this

/-- **The integral of the kernel.** -/
theorem kern_int (h : Slow C f) (h0 : 0 ≤ s) (h1 : s < 1) :
    ∫ p, kern f s p ∂(twin r).prod (twin r) = ((∫ x, f x * ∫ z, f (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) ∂gauss (Fin r) : ℝ) : ℂ) := by
  have hs : s / 2 < 1 / 2 := by linarith
  have ik : Integrable (kern f s) ((twin r).prod (twin r)) := (roof_int h h1).mono' (kern_meas h s).aestronglyMeasurable (Eventually.of_forall (kern_le h0))
  rw [integral_prod _ ik, integral_prod _ ik.integral_prod_left]
  simp only [denser_int h0 h1 h.meas]
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  -- the inner integral over the last variable
  let g (w y : Fin r → ℝ) : ℂ := ∫ v, kern f s ((x, w), (y, v)) ∂gauss (Fin r)
  set E := ∫ v : Fin r → ℝ, Real.exp (s / 2 * len v) ∂gauss (Fin r)
  have iE := len_int (r := r) hs
  have iy : Integrable (fun y : Fin r → ℝ => |f y| * Real.exp (s / 2 * len y)) (gauss (Fin r)) := by
    have w := h.weight hs
    have : Integrable (fun y : Fin r → ℝ => (|f y| * Real.exp (s / 2 * len y)) * E) (gauss (Fin r)) := by
      refine w.integral_prod_left.congr (Eventually.of_forall fun y => ?_)
      simp only [len2, mul_add, Real.exp_add]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
    have E0 : E ≠ 0 := (integral_exp_pos iE).ne'
    refine (this.div_const E).congr (Eventually.of_forall fun y => ?_)
    simp only; field_simp
  have joint : Measurable fun q : ((Fin r → ℝ) × (Fin r → ℝ)) × (Fin r → ℝ) => kern f s ((x, q.1.1), (q.1.2, q.2)) :=
    (kern_meas h s).comp ((measurable_const.prodMk measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have bd (w y v : Fin r → ℝ) : ‖kern f s ((x, w), (y, v))‖ ≤ (|f x| * Real.exp (s / 2 * len x)) * (Real.exp (s / 2 * len w) * (|f y| * Real.exp (s / 2 * len y))) * Real.exp (s / 2 * len v) := by
    refine (kern_le h0 _).trans_eq ?_
    simp only [roof, len2, mul_add, Real.exp_add]; ring
  have ig : Integrable (Function.uncurry g) ((gauss (Fin r)).prod (gauss (Fin r))) := by
    refine (((iE.mul_prod iy).const_mul (|f x| * Real.exp (s / 2 * len x))).mul_const E).mono' joint.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    refine (norm_integral_le_of_norm_le (iE.const_mul _) (Eventually.of_forall fun v => bd q.1 q.2 v)).trans_eq ?_
    rw [integral_const_mul]
  have split (w : Fin r → ℝ) : ∫ q, kern f s ((x, w), q) ∂twin r = ∫ y, g w y ∂gauss (Fin r) := by
    refine integral_prod _ ?_
    have mq : Measurable fun q : (Fin r → ℝ) × (Fin r → ℝ) => kern f s ((x, w), q) := (kern_meas h s).comp measurable_prodMk_left
    refine ((h.weight hs).const_mul (|f x| * Real.exp (s / 2 * len2 (x, w)))).mono' mq.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    exact kern_le h0 ((x, w), q)
  simp only [split]
  rw [integral_integral_swap ig]
  have last (y : Fin r → ℝ) : ∫ w, g w y ∂gauss (Fin r) = ((f x * (denser s x y * f y) : ℝ) : ℂ) := by
    simp only [g, kern]
    simp only [integral_const_mul]
    rw [denser_mehler h0 h1]; push_cast; ring
  simp only [last]
  rw [integral_complex_ofReal, integral_const_mul]

/-- **The power series of correlated means.** -/
theorem corr_series (h : Slow C f) (h0 : 0 ≤ s) (h1 : s < 1) :
    HasSum (fun m : ℕ => s ^ m * coef f m) (∫ x, f x * ∫ z, f (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) ∂gauss (Fin r)) := by
  have := kern_sum h h0 h1
  rwa [kern_int h h0 h1, Complex.ofReal_re] at this
end GaussianCenters
#print axioms GaussianCenters.corr_series
