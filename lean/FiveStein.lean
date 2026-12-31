import FiveHermite
import FiveCrown
/-! **The gradient identity** `K = χ'`: the trace of the prediction matrix is the derivative of the curve of the maximum. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r m : ℕ} {e : Fin (r + 1) → Ev r} {C : ℝ}

/-- How often an index occurs in a word. -/
def freq (I : Fin m → Fin r) (i : Fin r) : ℕ := (Finset.univ.filter fun j => I j = i).card

theorem word_freq (I : Fin m → Fin r) (g : Fin r → ℂ) : ∏ j, g (I j) = ∏ i, g i ^ freq I i := by
  rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin m)) I]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2], Finset.prod_const, freq]

/-- **The moments of words are Hermite moments.** -/
theorem moment_herm {f : (Fin r → ℝ) → ℝ} (h : Slow C f) (I : Fin m → Fin r) : (moment f I).re = ∫ x, f x * ∏ i, herm (freq I i) (x i) ∂gauss (Fin r) := by
  have a : moment f I = ∫ x, ((f x * ∏ i, herm (freq I i) (x i) : ℝ) : ℂ) ∂gauss (Fin r) := by
    rw [moment, integral_prod _ (word_int h I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_const_mul]
    have b (w : Fin r → ℝ) : ∏ j, cx (x, w) (I j) = ∏ i, ((x i : ℂ) + w i * Complex.I) ^ freq I i := word_freq I fun i => cx (x, w) i
    simp only [b]
    rw [show gauss (Fin r) = Measure.pi fun _ : Fin r => gaussianReal 0 1 from rfl, integral_fintype_prod_eq_prod (fun i (w : ℝ) => ((x i : ℂ) + w * Complex.I) ^ freq I i)]
    simp only [wick]
    push_cast; rfl
  rw [a, integral_complex_ofReal, Complex.ofReal_re]

theorem freq_cons (I : Fin m → Fin r) (i k : Fin r) : freq (Fin.cons i I : Fin (m + 1) → Fin r) k = (if i = k then 1 else 0) + freq I k := by
  simp only [freq, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp

/-- Resampling one coordinate keeps the law. -/
theorem redraw (i : Fin r) : MeasurePreserving (fun p : (Fin r → ℝ) × ℝ => Function.update p.1 i p.2) ((gauss (Fin r)).prod (gaussianReal 0 1)) (gauss (Fin r)) := by
  have mu : Measurable fun p : (Fin r → ℝ) × ℝ => Function.update p.1 i p.2 := by
    refine measurable_pi_iff.2 fun k => ?_
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; fun_prop
    · simp only [Function.update_of_ne hk]; fun_prop
  refine ⟨mu, ?_⟩
  have eq : gauss (Fin r) = Measure.pi fun _ : Fin r => gaussianReal 0 1 := rfl
  rw [eq]
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply mu (MeasurableSet.univ_pi hs)]
  have pre : (fun p : (Fin r → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) = (Set.univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by have := h i; rwa [Function.update_self] at this⟩
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact mem_univ _
      · have := h k; rw [Function.update_of_ne hk] at this ⊢; exact this
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact h2
      · have := h1 k; rw [Function.update_of_ne hk] at this ⊢; exact this
  rw [pre, Measure.prod_prod, Measure.pi_pi, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, measure_univ, mul_one, ← Finset.prod_erase_mul (Finset.univ : Finset (Fin r)) _ (Finset.mem_univ i)]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- A vector with a moved coordinate. -/
theorem update_axis (x : Fin r → ℝ) (i : Fin r) (t t' : ℝ) : (toLp 2 (Function.update x i t') : Ev r) = toLp 2 (Function.update x i t) + (t' - t) • axis i := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [axis]
  · simp [axis, hk]

/-- The slope of the maximum along a coordinate, away from ties. -/
theorem slice_deriv (h : Simplex r e) (x : Fin r → ℝ) (i : Fin r) {t : ℝ} (u : ∃ j, First e j (toLp 2 (Function.update x i t)) ∧ 0 < lead h j (toLp 2 (Function.update x i t))) :
    HasDerivAt (fun t => crest e (toLp 2 (Function.update x i t))) (ballot e (axis i) (toLp 2 (Function.update x i t))) t := by
  obtain ⟨j, fj, lj⟩ := u
  set y : ℝ → Ev r := fun t => toLp 2 (Function.update x i t) with hy
  have ey (t' : ℝ) : y t' = y t + (t' - t) • axis i := update_axis x i t t'
  have near : ∀ᶠ t' in 𝓝 t, crest e (y t') = ⟪e j, y t⟫ + (t' - t) * ⟪e j, axis i⟫ - mean (top e) := by
    have c : ∀ᶠ t' in 𝓝 t, |t' - t| < lead h j (y t) / 2 := by
      have : Tendsto (fun t' : ℝ => |t' - t|) (𝓝 t) (𝓝 |t - t|) := ((continuous_id.sub continuous_const).abs).tendsto t
      rw [sub_self, abs_zero] at this
      exact this.eventually_lt_const (half_pos lj)
    filter_upwards [c] with t' ht
    have l := lead_lip h j (y t') (y t)
    have n : ‖y t' - y t‖ = |t' - t| := by rw [ey, add_sub_cancel_left, norm_smul, axis_norm, mul_one, Real.norm_eq_abs]
    rw [n] at l
    have p : 0 < lead h j (y t') := by have := (abs_le.mp l).1; linarith
    have m : top e (y t') = ⟪e j, y t'⟫ := by
      refine le_antisymm (top_le fun k => ?_) (le_top e _ j)
      by_cases hk : k = j
      · rw [hk]
      · have a : ⟪e k, y t'⟫ ≤ foil e j (others h j) (y t') := Finset.le_sup' (fun k => ⟪e k, y t'⟫) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
        have : 0 < ⟪e j, y t'⟫ - foil e j (others h j) (y t') := p
        linarith
    rw [crest, m, ey t', inner_add_right, inner_smul_right]
  have d : HasDerivAt (fun t' : ℝ => ⟪e j, y t⟫ + (t' - t) * ⟪e j, axis i⟫ - mean (top e)) ⟪e j, axis i⟫ t := by
    have := ((((hasDerivAt_id t).sub_const t).mul_const ⟪e j, axis i⟫).const_add ⟪e j, y t⟫).sub_const (mean (top e))
    simpa using this
  have b : ballot e (axis i) (y t) = ⟪e j, axis i⟫ := by rw [ballot, win_first fj, real_inner_comm]
  rw [show ballot e (axis i) (toLp 2 (Function.update x i t)) = ⟪e j, axis i⟫ from b]
  exact d.congr_of_eventuallyEq near

theorem word_slow (n : Fin r → ℕ) {f : (Fin r → ℝ) → ℝ} (hf : Slow C f) : Integrable (fun x => f x * ∏ i, herm (n i) (x i)) (gauss (Fin r)) := by
  have sq1 : MemLp f 2 (gauss (Fin r)) := by
    refine (memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mpr ?_
    have w := gauss_exp 0 4 r
    refine (w.const_mul (C ^ 2 * 4)).mono' (hf.meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    have l : len x = ‖(toLp 2 x : Ev r)‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    have a := hf.le x
    rw [l] at a
    have n0 := norm_nonneg (toLp 2 x : Ev r)
    have b : 1 + ‖(toLp 2 x : Ev r)‖ ^ 2 ≤ 2 * (‖(toLp 2 x : Ev r)‖ + 1) ^ 2 := by nlinarith
    have C0 := hf.pos
    rw [Real.norm_eq_abs, abs_pow]
    calc |f x| ^ 2 ≤ (C * (2 * (‖(toLp 2 x : Ev r)‖ + 1) ^ 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (a.trans (mul_le_mul_of_nonneg_left b C0)) 2
      _ = _ := by simp; ring
  have sq2 : MemLp (fun x : Fin r → ℝ => ∏ i, herm (n i) (x i)) 2 (gauss (Fin r)) := by
    have mm : Measurable fun x : Fin r → ℝ => ∏ i, herm (n i) (x i) := Finset.measurable_fun_prod _ fun i _ => (herm_cont _).measurable.comp (measurable_pi_apply i)
    refine (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).mpr ?_
    have : Integrable (fun x : Fin r → ℝ => ∏ i, herm (n i) (x i) * herm (n i) (x i)) (gauss (Fin r)) :=
      Integrable.fintype_prod (f := fun i (t : ℝ) => herm (n i) t * herm (n i) t) fun i => ((herm_tempered (n i)).mul (herm_tempered (n i))).int
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [sq, Finset.prod_mul_distrib]
  exact sq1.integrable_mul sq2

/-- **Integration by parts for the maximum** against products of Hermite polynomials. -/
theorem stein_top (h : Simplex r e) (i : Fin r) (n : Fin r → ℕ) :
    ∫ x : Fin r → ℝ, ballot e (axis i) (toLp 2 x) * ∏ k, herm (n k) (x k) ∂gauss (Fin r) = ∫ x : Fin r → ℝ, crest e (toLp 2 x) * ∏ k, herm ((if i = k then 1 else 0) + n k) (x k) ∂gauss (Fin r) := by
  have rd := redraw (r := r) i
  have b1 := word_slow n (mild_flat ((ballot_within h (axis i)).mild))
  have b2 := word_slow (fun k => (if i = k then 1 else 0) + n k) (mild_flat ((crest_lip h).mild))
  have trans {g : (Fin r → ℝ) → ℝ} (ig : Integrable g (gauss (Fin r))) : ∫ x, g x ∂gauss (Fin r) = ∫ x, ∫ t, g (Function.update x i t) ∂gaussianReal 0 1 ∂gauss (Fin r) := by
    have im := integral_map (μ := (gauss (Fin r)).prod (gaussianReal 0 1)) rd.measurable.aemeasurable (f := g) (by rw [rd.map_eq]; exact ig.aestronglyMeasurable)
    rw [rd.map_eq] at im
    have j : Integrable (fun p : (Fin r → ℝ) × ℝ => g (Function.update p.1 i p.2)) ((gauss (Fin r)).prod (gaussianReal 0 1)) := rd.integrable_comp_of_integrable ig
    rw [im, integral_prod _ j]
  rw [trans b1, trans b2]
  have un : ∀ᵐ x ∂gauss (Fin r), ∃ j, First e j (toLp 2 x) ∧ 0 < lead h j (toLp 2 x) := by
    have u := win_unique h
    have eq : gau (1 : Mt r) = (gauss (Fin r)).map (toLp 2) := by rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one]
    rw [eq] at u
    exact ae_of_ae_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable u
  have un' := Measure.ae_ae_of_ae_prod (rd.quasiMeasurePreserving.ae un)
  refine integral_congr_ae ?_
  filter_upwards [un'] with x hx
  have split (l : Fin r → ℕ) (t : ℝ) : ∏ k, herm (l k) (Function.update x i t k) = herm (l i) t * ∏ k ∈ Finset.univ.erase i, herm (l k) (x k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have same : ∏ k ∈ Finset.univ.erase i, herm ((if i = k then 1 else 0) + n k) (x k) = ∏ k ∈ Finset.univ.erase i, herm (n k) (x k) :=
    Finset.prod_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk).symm, zero_add]
  simp only [split, same, if_true]
  simp only [← mul_assoc]
  rw [integral_mul_const, integral_mul_const]
  congr 1
  have lip : LipschitzWith 1 fun t => crest e (toLp 2 (Function.update x i t)) := by
    refine LipschitzWith.of_dist_le_mul fun t t' => ?_
    rw [Real.dist_eq, Real.dist_eq]
    have := (crest_lip h).abs (toLp 2 (Function.update x i t)) (toLp 2 (Function.update x i t'))
    rw [update_axis x i t' t, add_sub_cancel_left, norm_smul, axis_norm, mul_one, Real.norm_eq_abs] at this
    rw [update_axis x i t' t]
    simpa using this
  rw [add_comm 1 (n i), ← stein_line lip (n i)]
  refine integral_congr_ae ?_
  filter_upwards [hx] with t ht
  rw [(slice_deriv h x i ht).deriv]

/-- **The coefficients of the gradient identity.** -/
theorem clues_up (h : Simplex r e) (m : ℕ) : clues e m = up (chi e) m := by
  have a (i : Fin r) (I : Fin m → Fin r) : (moment (fun x : Fin r → ℝ => ballot e (axis i) (toLp 2 x)) I).re = (moment (fun x : Fin r → ℝ => crest e (toLp 2 x)) (Fin.cons i I : Fin (m + 1) → Fin r)).re := by
    rw [moment_herm (mild_flat ((ballot_within h (axis i)).mild)), moment_herm (mild_flat ((crest_lip h).mild)), stein_top h]
    simp only [freq_cons]
  have s : ∑ i : Fin r, ∑ I : Fin m → Fin r, (moment (fun x : Fin r → ℝ => crest e (toLp 2 x)) (Fin.cons i I : Fin (m + 1) → Fin r)).re ^ 2 = ∑ I : Fin (m + 1) → Fin r, (moment (fun x : Fin r → ℝ => crest e (toLp 2 x)) I).re ^ 2 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin r) _ _ fun p => rfl
  change ∑ i, (m.factorial : ℝ)⁻¹ * ∑ I : Fin m → Fin r, (moment (fun x : Fin r → ℝ => ballot e (axis i) (toLp 2 x)) I).re ^ 2 = ((m:ℝ) + 1) * (((m + 1).factorial : ℝ)⁻¹ * ∑ I : Fin (m + 1) → Fin r, (moment (fun x : Fin r → ℝ => crest e (toLp 2 x)) I).re ^ 2)
  simp only [a]
  rw [← Finset.mul_sum, s, Nat.factorial_succ]
  have : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  push_cast; field_simp

/-- **The gradient identity.** -/
theorem clue_slope (h : Simplex r e) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : clue e (s • 1) = ser (up (chi e)) s := by
  rw [clue_ser h hs, funext (clues_up h)]
end GaussianCenters
#print axioms GaussianCenters.clue_slope
