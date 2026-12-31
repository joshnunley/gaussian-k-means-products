import FiveRace
/-! **Integrals of powers** of the normal density and distribution function, and their recursion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

theorem bell_int : Integrable bell := integrable_gaussianPDFReal 0 1
theorem cdf_nonneg (t : ℝ) : 0 ≤ cdf t := setIntegral_nonneg measurableSet_Iic fun x _ => (bell_pos x).le
theorem cdf_le (t : ℝ) : cdf t ≤ 1 := by
  have a : ∫ x, bell x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [← a]
  exact setIntegral_le_integral bell_int (Eventually.of_forall fun x => (bell_pos x).le)

theorem cdf_deriv (t : ℝ) : HasDerivAt cdf (bell t) t := by
  have a : cdf = fun t => cdf 0 + ∫ x in (0:ℝ)..t, bell x := by
    funext t
    have := intervalIntegral.integral_Iic_sub_Iic (μ := volume) (f := bell) (a := 0) (b := t) bell_int.integrableOn bell_int.integrableOn
    rw [← this, cdf, cdf]; ring
  rw [a]
  exact (intervalIntegral.integral_hasDerivAt_right (bell_cont.intervalIntegrable _ _) bell_cont.stronglyMeasurable.stronglyMeasurableAtFilter bell_cont.continuousAt).const_add _

theorem cdf_cont : Continuous cdf := continuous_iff_continuousAt.mpr fun x => (cdf_deriv x).continuousAt

theorem bell_le (x : ℝ) : bell x ≤ 1 := by
  rw [bell_eq]
  have a : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
  have b : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact mul_le_one₀ a (Real.exp_pos _).le b

/-- The integrand of the mixed integrals, without one density. -/
def grain (p q m : ℕ) (x : ℝ) : ℝ := x ^ m * (bell x ^ p * cdf x ^ q)

theorem grain_tempered (p q m : ℕ) : Tempered (grain p q m) := by
  refine ⟨(by unfold grain; exact ((continuous_pow m).mul ((bell_cont.pow p).mul (cdf_cont.pow q))).aestronglyMeasurable), 1, m, fun x => ?_⟩
  have a : bell x ^ p * cdf x ^ q ≤ 1 := mul_le_one₀ (pow_le_one₀ (bell_pos x).le (bell_le x)) (pow_nonneg (cdf_nonneg x) q) (pow_le_one₀ (cdf_nonneg x) (cdf_le x))
  have b : 0 ≤ bell x ^ p * cdf x ^ q := mul_nonneg (pow_nonneg (bell_pos x).le p) (pow_nonneg (cdf_nonneg x) q)
  rw [grain, abs_mul, abs_of_nonneg b, abs_pow, one_mul]
  calc |x| ^ m * (bell x ^ p * cdf x ^ q) ≤ |x| ^ m * 1 := mul_le_mul_of_nonneg_left a (by positivity)
    _ ≤ (1 + |x|) ^ m := by rw [mul_one]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) m

/-- The mixed integrals `∫ xᵐ φ^{p+1} Φ^{r-p}`. -/
def brew (r p m : ℕ) : ℝ := ∫ x, grain p (r - p) m x ∂gaussianReal 0 1

theorem grain_succ (p q m : ℕ) (x : ℝ) : bell x * grain p q m x = grain (p + 1) q m x := by simp only [grain]; ring

theorem grain_int (p q m : ℕ) : Integrable (grain (p + 1) q m) := by
  have := normal_integrable.mp (grain_tempered p q m).int
  simpa only [smul_eq_mul, grain_succ] using this

theorem brew_eq (r p m : ℕ) : brew r p m = ∫ x, grain (p + 1) (r - p) m x := by
  rw [brew, normal_integral]; simp only [smul_eq_mul, grain_succ]

theorem grain_zero (p q m : ℕ) : Tendsto (grain (p + 1) q m) atTop (𝓝 0) ∧ Tendsto (grain (p + 1) q m) atBot (𝓝 0) := by
  have := (grain_tempered p q m).vanish
  have e : (fun x => grain p q m x * bell x) = grain (p + 1) q m := funext fun x => by rw [mul_comm, grain_succ]
  rwa [e] at this

theorem total_zero {F F' : ℝ → ℝ} (h : ∀ x, HasDerivAt F (F' x) x) (i : Integrable F') (t : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0)) : ∫ x, F' x = 0 := by
  have := integral_of_hasDerivAt_of_tendsto h i t.2 t.1
  rwa [sub_zero] at this

/-- **The recursion**, first case. -/
theorem brew_one (r p : ℕ) : brew r p 1 = ((r - p : ℕ) : ℝ) * brew r (p + 1) 0 / (p + 1) := by
  have d (x : ℝ) : HasDerivAt (grain (p + 1) (r - p) 0) (-((p + 1 : ℝ) * grain (p + 1) (r - p) 1 x) + ((r - p : ℕ) : ℝ) * grain (p + 2) (r - (p + 1)) 0 x) x := by
    have a := ((bell_deriv x).fun_pow (p + 1)).fun_mul ((cdf_deriv x).fun_pow (r - p))
    have e : grain (p + 1) (r - p) 0 = fun x => bell x ^ (p + 1) * cdf x ^ (r - p) := funext fun x => by simp [grain]
    rw [e]
    refine a.congr_deriv ?_
    simp only [grain, show r - p - 1 = r - (p + 1) by omega]
    push_cast; ring
  have i1 : Integrable fun x => -((p + 1 : ℝ) * grain (p + 1) (r - p) 1 x) := ((grain_int p (r - p) 1).const_mul (p + 1 : ℝ)).neg
  have i2 := (grain_int (p + 1) (r - (p + 1)) 0).const_mul ((r - p : ℕ) : ℝ)
  have z := total_zero d (i1.add i2) (grain_zero p (r - p) 0)
  rw [integral_add i1 i2, integral_neg, integral_const_mul, integral_const_mul, ← brew_eq, ← brew_eq] at z
  rw [eq_div_iff (by positivity)]; linarith

/-- **The recursion.** -/
theorem brew_step (r p m : ℕ) : brew r p (m + 2) = ((m + 1 : ℝ) * brew r p m + ((r - p : ℕ) : ℝ) * brew r (p + 1) (m + 1)) / (p + 1) := by
  have d (x : ℝ) : HasDerivAt (grain (p + 1) (r - p) (m + 1)) ((m + 1 : ℝ) * grain (p + 1) (r - p) m x + (-((p + 1 : ℝ) * grain (p + 1) (r - p) (m + 2) x) + ((r - p : ℕ) : ℝ) * grain (p + 2) (r - (p + 1)) (m + 1) x)) x := by
    have a := (hasDerivAt_pow (m + 1) x).fun_mul (((bell_deriv x).fun_pow (p + 1)).fun_mul ((cdf_deriv x).fun_pow (r - p)))
    refine a.congr_deriv ?_
    simp only [grain, show r - p - 1 = r - (p + 1) by omega]
    push_cast; ring
  have i0 := (grain_int p (r - p) m).const_mul (m + 1 : ℝ)
  have i1 : Integrable fun x => -((p + 1 : ℝ) * grain (p + 1) (r - p) (m + 2) x) := ((grain_int p (r - p) (m + 2)).const_mul (p + 1 : ℝ)).neg
  have i2 : Integrable fun x => ((r - p : ℕ) : ℝ) * grain (p + 2) (r - (p + 1)) (m + 1) x := (grain_int (p + 1) (r - (p + 1)) (m + 1)).const_mul ((r - p : ℕ) : ℝ)
  have i3 : Integrable fun x => -((p + 1 : ℝ) * grain (p + 1) (r - p) (m + 2) x) + ((r - p : ℕ) : ℝ) * grain (p + 2) (r - (p + 1)) (m + 1) x := i1.add i2
  have z := total_zero d (i0.add i3) (grain_zero p (r - p) (m + 1))
  rw [integral_add i0 i3, integral_add i1 i2, integral_neg, integral_const_mul, integral_const_mul, integral_const_mul, ← brew_eq, ← brew_eq, ← brew_eq] at z
  rw [eq_div_iff (by positivity)]; linarith

/-- A polynomial by its coefficients. -/
def horner : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: L, x => c + x * horner L x

/-- A linear functional by its values on the powers. -/
def feed : List ℝ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | c :: L, f => c * f 0 + feed L fun i => f (i + 1)

theorem horner_feed (p q : ℕ) : ∀ (L : List ℝ) (n : ℕ), Integrable (fun x => x ^ n * horner L x * (bell x ^ p * cdf x ^ q)) (gaussianReal 0 1) ∧
    ∫ x, x ^ n * horner L x * (bell x ^ p * cdf x ^ q) ∂gaussianReal 0 1 = feed L fun i => ∫ x, grain p q (i + n) x ∂gaussianReal 0 1
  | [], n => by simp [horner, feed]
  | c :: L, n => by
    obtain ⟨i, e⟩ := horner_feed p q L (n + 1)
    have j := (grain_tempered p q n).int.const_mul c
    have s : (fun x => x ^ n * horner (c :: L) x * (bell x ^ p * cdf x ^ q)) = fun x => c * grain p q n x + x ^ (n + 1) * horner L x * (bell x ^ p * cdf x ^ q) := funext fun x => by
      simp only [horner, grain]; ring
    rw [s]
    refine ⟨j.add i, ?_⟩
    rw [integral_add j i, integral_const_mul, e, feed, zero_add]
    congr 2
    funext t; rw [show t + (n + 1) = t + 1 + n by ring]

/-- **The one-dimensional integrals by mixed integrals.** -/
theorem tone_brew (r a : ℕ) (S L : List ℕ) (P : List ℝ) (hS : S = L.map (· + 1)) (h : ∀ x, herm a x * (L.map fun n => -herm n x).prod = horner P x) :
    pace r a S = feed P (brew r S.length) ^ 2 := by
  subst hS
  rw [pace]
  congr 1
  have p (x : ℝ) : ∀ L : List ℕ, ((L.map (· + 1)).map fun n => slice n x).prod = (L.map fun n => -herm n x).prod * bell x ^ L.length := fun L => by
    induction L with
    | nil => simp
    | cons n L ih => rw [List.map_cons, List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons, slice]; ring
  have a' := (horner_feed (L.map (· + 1)).length (r - (L.map (· + 1)).length) P 0).2
  simp only [add_zero, pow_zero, one_mul] at a'
  change _ = feed P fun i => brew r (L.map (· + 1)).length i
  simp only [brew]
  rw [← a']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change herm a x * (cdf x ^ (r - Multiset.card ((L.map (· + 1) : List ℕ) : Multiset ℕ)) * (((L.map (· + 1) : List ℕ) : Multiset ℕ).map fun n => slice n x).prod) = horner P x * (bell x ^ (L.map (· + 1)).length * cdf x ^ (r - (L.map (· + 1)).length))
  rw [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_card, p, ← h, List.length_map]; ring
end GaussianCenters
#print axioms GaussianCenters.tone_brew
#print axioms GaussianCenters.brew_step
