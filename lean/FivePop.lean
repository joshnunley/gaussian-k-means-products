import FiveTop
import FiveSimplex
import RigidUniformStability
import RigidGaussianQuantization
/-! **The population problem**: the best value, its attainment and its stability, from the classification of optimal Gaussian quantizers. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Module
open Lloyd.Geometry Lloyd.Gauss
open Projection.Law (gau Ev)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
section law
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem normalizer_eq : normalizer E = ∫ x : E, kernel x := by
  simp only [normalizer, amount]
  simp

/-- The Gaussian mean of the classification is the mean under the standard law. -/
theorem expectG_std (f : E → ℝ) : expectG f = ∫ x, f x ∂stdGaussian E := by
  have pos : 0 < normalizer E := normalizer_pos E
  have ik : Integrable (kernel : E → ℝ) := kernel_int
  have k0 (x : E) : 0 ≤ kernel x := (Real.exp_pos _).le
  have mk : Measurable (kernel : E → ℝ) := kernel_cont.measurable
  let ρ : Measure E := volume.withDensity fun x => ENNReal.ofReal (kernel x / normalizer E)
  have md : Measurable fun x : E => ENNReal.ofReal (kernel x / normalizer E) := (mk.div_const _).ennreal_ofReal
  have int (g : E → ℂ) : ∫ x, g x ∂ρ = (∫ x, (kernel x : ℂ) * g x) / normalizer E := by
    rw [integral_withDensity_eq_integral_toReal_smul md (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ENNReal.toReal_ofReal (div_nonneg (k0 x) pos.le), Complex.real_smul]; push_cast; ring
  have prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (ik.div_const _) (Eventually.of_forall fun x => div_nonneg (k0 x) pos.le), integral_div, ← normalizer_eq, div_self pos.ne', ENNReal.ofReal_one]
  have law : ρ = stdGaussian E := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply, charFun_stdGaussian, int]
    have c := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := 1 / 2) (by norm_num) Complex.I t
    have c0 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := 1 / 2) (by norm_num) 0 t
    have e1 : ∫ x : E, (kernel x : ℂ) * Complex.exp (⟪x, t⟫ * Complex.I) = ∫ v : E, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [kernel]
      rw [Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
      congr 1; push_cast; ring
    have e0 : (normalizer E : ℂ) = ∫ v : E, Complex.exp (-(1 / 2 : ℂ) * ‖v‖ ^ 2 + 0 * ⟪t, v⟫) := by
      rw [normalizer_eq, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [kernel]
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [e1, c]
    have n0 : (normalizer E : ℂ) ≠ 0 := by exact_mod_cast pos.ne'
    rw [div_eq_iff n0, e0, c0]
    rw [show (Complex.exp (0 ^ 2 * (‖t‖:ℂ) ^ 2 / (4 * (1 / 2)))) = 1 by simp, mul_one, mul_comm]
    congr 1
    congr 1
    rw [Complex.I_sq]; ring
  rw [← law, integral_withDensity_eq_integral_toReal_smul md (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), expectG, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (k0 x) pos.le), smul_eq_mul]; ring
end law

variable {d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The best score of a row with a tuple of sites. -/
def worth (A : Fin (r + 1) → Ev d) (x : Fin d → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j => x ⬝ᵥ (A j).ofLp - ‖A j‖ ^ 2 / 2

/-- The population value of a tuple of sites. -/
def popvalue (A : Fin (r + 1) → Ev d) : ℝ := ∫ x, worth A x ∂Projection.Gibbs.gauss (Fin d)

theorem worth_top (A : Fin (r + 1) → Ev d) (x : Fin d → ℝ) : worth A x = topScore A 0 (toLp 2 x) := by
  unfold worth topScore
  refine Finset.sup'_congr _ rfl fun j _ => ?_
  simp [score, EuclideanSpace.inner_eq_star_dotProduct]

theorem gain_pop (A : Fin (r + 1) → Ev d) : Lloyd.Geometry.gain A = popvalue A := by
  rw [Lloyd.Geometry.gain, revenue, expectG_std, popvalue, ← map_pi_eq_stdGaussian, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable (top_continuous A 0).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun x => (worth_top A x).symm)

theorem gain_simplex (h : Simplex r e) {t : ℝ} (ht : 0 ≤ t) : Lloyd.Geometry.gain (fun j => t • e j) = t * mean (top e) - t ^ 2 / 2 := by
  have p (x : Ev r) : topScore (fun j => t • e j) 0 x = t * top e x - t ^ 2 / 2 := by
    have q (j) : score (t • e j) x + (0 : Fin (r + 1) → ℝ) j = t * ⟪e j, x⟫ - t ^ 2 / 2 := by
      simp only [score, inner_smul_left, norm_smul, h.norm, Real.norm_eq_abs, mul_one, sq_abs, Pi.zero_apply, add_zero]; simp
    refine le_antisymm (Lloyd.Geometry.top_le fun j => ?_) ?_
    · rw [q j]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left (GaussianCenters.le_top e x j) ht) _
    · obtain ⟨j, hj⟩ := exists_top e x
      rw [hj, ← q j]; exact Lloyd.Geometry.le_top (fun j => t • e j) 0 x j
  rw [Lloyd.Geometry.gain, revenue, expectG_std]
  simp only [p]
  have i : Integrable (top e) (stdGaussian (Ev r)) := by
    rw [← multivariateGaussian_zero_one]; exact (top_lip h).mild.int 1
  rw [integral_sub (i.const_mul t) (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rw [mean, ← multivariateGaussian_zero_one]

/-- **The optimal value and the optimal inner products.** -/
theorem pop_best (h : Simplex r e) : 0 < mean (top e) ∧ explained (Fin (r + 1)) = mean (top e) ^ 2 ∧ 
    ∀ i j : Fin (r + 1), bestScale (Fin (r + 1)) ^ 2 * ((if i = j then (1:ℝ) else 0) - 1 / (Fintype.card (Fin (r + 1)) : ℝ)) = mean (top e) ^ 2 * ⟪e i, e j⟫ := by
  have r0 := h.pos
  have r1 : (0:ℝ) < r := Nat.cast_pos.mpr r0
  have nt : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have fr : finrank ℝ (Ev r) = r := by simp
  set b := bestScale (Fin (r + 1))
  have b0 : 0 < b := scale_positive (ι := Fin (r + 1))
  set t := √((r:ℝ) / (r + 1)) * b with ht
  have t0 : 0 < t := by positivity
  have t2 : t ^ 2 = r / (r + 1) * b ^ 2 := by rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
  have g (i j) : ⟪t • e i, t • e j⟫ = b ^ 2 * ((if i = j then (1:ℝ) else 0) - 1 / (Fintype.card (Fin (r + 1)) : ℝ)) := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq, t2, h.gram, Fintype.card_fin]
    push_cast; field_simp
  have v := distortion_of_gram (A := fun j => t • e j) (by rw [fr]; simp) g
  rw [distortion_identity, gain_simplex h t0.le] at v
  have low := all_dimensions_bound (fun _ : Fin (r + 1) => (0 : Ev r))
  have z : Lloyd.Geometry.gain (fun _ : Fin (r + 1) => (0 : Ev r)) = 0 := by
    have := gain_simplex h (le_refl 0)
    simpa using this
  rw [distortion_identity, z] at low
  have a0 : 0 < mean (top e) := by
    by_contra q
    have := mul_nonneg t0.le (neg_nonneg.mpr (not_lt.mp q))
    have := pow_pos t0 2
    linarith
  have up := all_dimensions_bound (fun j => mean (top e) • e j)
  rw [distortion_identity, gain_simplex h a0.le] at up
  have eq : (t - mean (top e)) ^ 2 ≤ 0 := by nlinarith
  have te : t = mean (top e) := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm eq (sq_nonneg _)))
  refine ⟨a0, by rw [← te]; nlinarith, fun i j => ?_⟩
  rw [← g, inner_smul_left, inner_smul_right, RCLike.conj_to_real, te]; ring

/-- No tuple is better than the simplex of radius `a`. -/
theorem pop_le (h : Simplex r e) (A : Fin (r + 1) → Ev d) : popvalue A ≤ mean (top e) ^ 2 / 2 := by
  have nt : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by have := h.pos; omega)
  have := all_dimensions_bound A
  rw [distortion_identity, gain_pop, (pop_best h).2.1] at this
  linarith

/-- **Stability**: a nearly optimal tuple has nearly optimal inner products, uniformly in the dimension. -/
theorem pop_stable (h : Simplex r e) {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ d, ∀ A : Fin (r + 1) → Ev d, mean (top e) ^ 2 / 2 - η ≤ popvalue A →
    ∀ i j, |⟪A i, A j⟫ - mean (top e) ^ 2 * ⟪e i, e j⟫| ≤ δ := by
  have nt : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by have := h.pos; omega)
  obtain ⟨η, h0, H⟩ := stable_gram (Fin (r + 1)) hδ
  refine ⟨η / 2, by positivity, fun d A hA i j => ?_⟩
  have := H (Ev d) A (by rw [distortion_identity, gain_pop, (pop_best h).2.1]; linarith) i j
  rw [target, (pop_best h).2.2] at this
  exact this.le
end GaussianCenters
#print axioms GaussianCenters.pop_stable
