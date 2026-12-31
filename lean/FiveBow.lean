import FiveLink
/-! **The curve of a Lipschitz function**: the power series up to one, with a finite slope. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {s : ℝ} {f : Ev r → ℝ} {C L : ℝ} {e : Fin (r + 1) → Ev r}

theorem scalar_mem (hs : s ∈ Icc (0:ℝ) 1) : (0 : Mt r) ≤ s • 1 ∧ s • (1 : Mt r) ≤ 1 := by
  have a := scalar_mono (r := r) hs.1
  have b := scalar_mono (r := r) hs.2
  rw [zero_smul] at a; rw [one_smul] at b
  exact ⟨a, b⟩

/-- **The loss of agreement** is at most linear in the distance to one. -/
theorem agree_loss (h : Lip L f) (hs : s ∈ Icc (0:ℝ) 1) : ∫ x, f x ^ 2 ∂gau (1 : Mt r) - agree f (s • 1) ≤ L ^ 2 * r * (1 - s) := by
  have m := h.mild
  obtain ⟨h0, h1⟩ := scalar_mem (r := r) hs
  have r1 : (1 : Mt r) - s • 1 = (1 - s) • 1 := by rw [sub_smul, one_smul]
  obtain ⟨i, e⟩ := gau_twice h0 h1 (m.sq_int 1)
  have i2 : Integrable (fun x : Ev r => (∫ g, f (x + g) ∂gau (1 - s • (1 : Mt r))) ^ 2) (gau (s • 1)) := (m.avg _).sq_int _
  have tr : ∫ g : Ev r, ‖g‖ ^ 2 ∂gau (1 - s • (1 : Mt r)) = r * (1 - s) := by
    rw [gau_trace (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)), r1, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [← e, agree, ← integral_sub i.integral_prod_left i2]
  have b := integral_mono (i.integral_prod_left.sub i2) (integrable_const (L ^ 2 * (r * (1 - s)))) fun x => by
    have sh := m.shift x
    set mm := ∫ g', f (x + g') ∂gau (1 - s • (1 : Mt r)) with hmm
    simp only [Pi.sub_apply]
    -- the variance is at most the mean square around the value at the center
    have v : 0 ≤ (mm - f x) ^ 2 := sq_nonneg _
    have e2 : ∫ g, (f (x + g) - f x) ^ 2 ∂gau (1 - s • (1 : Mt r)) = ∫ g, f (x + g) ^ 2 ∂gau (1 - s • (1 : Mt r)) - 2 * f x * mm + f x ^ 2 := by
      have e3 (g : Ev r) : (f (x + g) - f x) ^ 2 = f (x + g) ^ 2 - 2 * f x * f (x + g) + f x ^ 2 := by ring
      simp only [e3]
      have i3 : Integrable (fun g => f (x + g) ^ 2 - 2 * f x * f (x + g)) (gau (1 - s • (1 : Mt r))) := (sh.sq_int _).sub ((sh.int _).const_mul _)
      rw [integral_add i3 (integrable_const _), integral_sub (sh.sq_int _) ((sh.int _).const_mul _), integral_const_mul]
      simp [hmm]
    have up : ∫ g, (f (x + g) - f x) ^ 2 ∂gau (1 - s • (1 : Mt r)) ≤ L ^ 2 * (r * (1 - s)) := by
      rw [← tr, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ((gau_moment _ 2).const_mul _) (Eventually.of_forall fun g => ?_)
      have := h.abs (x + g) x
      rw [add_sub_cancel_left] at this
      simp only
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    change ∫ g, f (x + g) ^ 2 ∂gau (1 - s • (1 : Mt r)) - mm ^ 2 ≤ _
    linarith
  simp only [Pi.sub_apply] at b
  refine b.trans_eq ?_
  simp only [integral_const, probReal_univ, one_smul]; ring

/-- The coefficients of the curve. -/
def bow (f : Ev r → ℝ) (m : ℕ) : ℝ := coef (fun x : Fin r → ℝ => f (toLp 2 x)) m

theorem bow_nonneg (f : Ev r → ℝ) (m : ℕ) : 0 ≤ bow f m := coef_nonneg _ m

theorem agree_one : agree f 1 = ∫ x, f x ^ 2 ∂gau (1 : Mt r) := by
  have z : gau (1 - 1 : Mt r) = Measure.dirac 0 := by rw [sub_self, gau_zero]
  simp only [agree, z]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_dirac, add_zero]

theorem bow_sum (h : Mild C f) (hs : s ∈ Ico (0:ℝ) 1) : HasSum (fun m : ℕ => bow f m * s ^ m) (agree f (s • 1)) := agree_series h hs.1 hs.2

section series
variable (h : Lip L f)
include h

theorem bow_partial (M : ℕ) (hs : s ∈ Ico (0:ℝ) 1) : ∑ m ∈ Finset.range M, bow f m * s ^ m ≤ agree f (s • 1) :=
  (bow_sum h.mild hs).summable.sum_le_tsum _ (fun m _ => mul_nonneg (bow_nonneg f m) (pow_nonneg hs.1 m)) |>.trans_eq (bow_sum h.mild hs).tsum_eq

theorem bow_summable : Summable (bow f) ∧ ∑' m, bow f m = agree f 1 := by
  have top : ∀ M, ∑ m ∈ Finset.range M, bow f m ≤ agree f 1 := fun M => by
    have c : Tendsto (fun s : ℝ => ∑ m ∈ Finset.range M, bow f m * s ^ m) (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.range M, bow f m * 1 ^ m)) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    simp only [one_pow, mul_one] at c
    refine le_of_tendsto c ?_
    filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
    refine (bow_partial h M hs).trans ?_
    obtain ⟨h0, h1⟩ := scalar_mem (r := r) ⟨hs.1, hs.2.le⟩
    rw [agree_one]
    exact avg_sq h.mild h0 h1
  have sm : Summable (bow f) := summable_of_sum_range_le (bow_nonneg f) top
  refine ⟨sm, le_antisymm (Real.tsum_le_of_sum_range_le (bow_nonneg f) top) ?_⟩
  have low (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : agree f 1 - L ^ 2 * r * (1 - s) ≤ ∑' m, bow f m := by
    have a := agree_loss h ⟨hs.1, hs.2.le⟩
    rw [← agree_one] at a
    have b := bow_sum h.mild hs
    have c := b.summable.tsum_le_tsum (g := bow f) (fun m => mul_le_of_le_one_right (bow_nonneg f m) (pow_le_one₀ hs.1 hs.2.le)) sm
    rw [b.tsum_eq] at c
    linarith
  have c : Tendsto (fun s : ℝ => agree f 1 - L ^ 2 * r * (1 - s)) (𝓝[<] 1) (𝓝 (agree f 1 - L ^ 2 * r * (1 - 1))) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  rw [sub_self, mul_zero, sub_zero] at c
  refine le_of_tendsto c ?_
  filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs using low s hs

/-- **The curve on the whole interval.** -/
theorem bow_ser (hs : s ∈ Icc (0:ℝ) 1) : agree f (s • 1) = ser (bow f) s := by
  rcases hs.2.lt_or_eq with h1 | h1
  · exact (bow_sum h.mild ⟨hs.1, h1⟩).tsum_eq.symm
  · rw [h1, one_smul, ← (bow_summable h).2]; simp [ser]

/-- **The slope at one.** -/
theorem bow_slope : Summable (up (bow f)) ∧ ser (up (bow f)) 1 ≤ L ^ 2 * r := by
  obtain ⟨sm, tot⟩ := bow_summable h
  have top (M : ℕ) : ∑ m ∈ Finset.range M, up (bow f) m ≤ L ^ 2 * r := by
    have k (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : ∑ m ∈ Finset.range M, bow f (m + 1) * ∑ i ∈ Finset.range (m + 1), s ^ i ≤ L ^ 2 * r := by
      have p : 0 < 1 - s := by linarith [hs.2]
      have a := agree_loss h ⟨hs.1, hs.2.le⟩
      rw [← agree_one, ← tot, ← (bow_sum h.mild hs).tsum_eq] at a
      change ∑' m, bow f m - ∑' m, bow f m * s ^ m ≤ _ at a
      rw [← sm.tsum_sub (bow_sum h.mild hs).summable] at a
      have nn (m : ℕ) : 0 ≤ bow f m - bow f m * s ^ m := sub_nonneg.mpr (mul_le_of_le_one_right (bow_nonneg f m) (pow_le_one₀ hs.1 hs.2.le))
      have b := (sm.sub (bow_sum h.mild hs).summable).sum_le_tsum (Finset.range (M + 1)) fun m _ => nn m
      have c := b.trans a
      rw [Finset.sum_range_succ'] at c
      have d : ∑ m ∈ Finset.range M, (bow f (m + 1) - bow f (m + 1) * s ^ (m + 1)) = (∑ m ∈ Finset.range M, bow f (m + 1) * ∑ i ∈ Finset.range (m + 1), s ^ i) * (1 - s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc, geom_sum_mul_neg]; ring
      rw [d, pow_zero, mul_one, sub_self, add_zero] at c
      exact le_of_mul_le_mul_right c p
    have c : Tendsto (fun s : ℝ => ∑ m ∈ Finset.range M, bow f (m + 1) * ∑ i ∈ Finset.range (m + 1), s ^ i) (𝓝[<] 1) (𝓝 (∑ m ∈ Finset.range M, bow f (m + 1) * ∑ i ∈ Finset.range (m + 1), (1:ℝ) ^ i)) :=
      (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
    have e : ∑ m ∈ Finset.range M, bow f (m + 1) * ∑ i ∈ Finset.range (m + 1), (1:ℝ) ^ i = ∑ m ∈ Finset.range M, up (bow f) m := Finset.sum_congr rfl fun m _ => by
      simp only [one_pow, Finset.sum_const, Finset.card_range, up]; rw [nsmul_eq_mul]; push_cast; ring
    rw [e] at c
    refine le_of_tendsto c ?_
    filter_upwards [Ico_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs using k s hs
  have nn := up_nonneg (bow_nonneg f)
  refine ⟨summable_of_sum_range_le nn top, ?_⟩
  simp only [ser, one_pow, mul_one]
  exact Real.tsum_le_of_sum_range_le nn top
end series

/-! ### The first two coefficients -/

theorem moment_zero (I : Fin 0 → Fin r) (f : Ev r → ℝ) (m : Mild C f) : (moment (fun x : Fin r → ℝ => f (toLp 2 x)) I).re = mean f := by
  have a : moment (fun x : Fin r → ℝ => f (toLp 2 x)) I = ((∫ p : (Fin r → ℝ) × (Fin r → ℝ), f (toLp 2 p.1) ∂twin r : ℝ) : ℂ) := by
    rw [moment, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp)
  have mm : Measurable fun x : Fin r → ℝ => f (toLp 2 x) := m.meas.comp (PiLp.continuous_toLp 2 _).measurable
  rw [a, Complex.ofReal_re, integral_fun_fst (μ := gauss (Fin r)) (ν := gauss (Fin r)) (fun x : Fin r → ℝ => f (toLp 2 x)), mean, ← gau_gauss mm]
  simp

theorem bow_zero (m : Mild C f) : bow f 0 = mean f ^ 2 := by
  rw [bow, coef]
  simp [moment_zero _ f m]

/-- The first moments. -/
theorem moment_one (I : Fin 1 → Fin r) (h : Lip L f) : (moment (fun x : Fin r → ℝ => f (toLp 2 x)) I).re = ∫ x : Ev r, f x * x (I 0) ∂gau (1 : Mt r) := by
  have m := h.mild
  have mm : Measurable fun x : Fin r → ℝ => f (toLp 2 x) := m.meas.comp (PiLp.continuous_toLp 2 _).measurable
  have i := word_int (mild_flat m) I
  have a := integral_re i
  rw [moment]
  change RCLike.re (∫ p, ((f (toLp 2 p.1) : ℝ) : ℂ) * ∏ j, cx p (I j) ∂twin r) = _
  rw [← a]
  have e (p : (Fin r → ℝ) × (Fin r → ℝ)) : RCLike.re (((f (toLp 2 p.1) : ℝ) : ℂ) * ∏ j, cx p (I j)) = f (toLp 2 p.1) * p.1 (I 0) := by
    simp [cx]
  simp only [e]
  rw [integral_fun_fst (μ := gauss (Fin r)) (ν := gauss (Fin r)) (fun x : Fin r → ℝ => f (toLp 2 x) * x (I 0)), ← gau_gauss (f := fun x => f (toLp 2 x) * x (I 0)) (mm.mul (measurable_pi_apply (I 0)))]
  simp

/-- A symmetric function has no first moment. -/
theorem first_zero (he : Simplex r e) (h : Lip L f) (sf : Sym e f) : ∫ x : Ev r, f x • x ∂gau (1 : Mt r) = 0 := by
  set V := ∫ x : Ev r, f x • x ∂gau (1 : Mt r) with hV
  have m := h.mild
  have iv : Integrable (fun x : Ev r => f x • x) (gau (1 : Mt r)) := by
    have a : Mild 1 fun g : Ev r => ‖g‖ := ⟨by fun_prop, fun g => by rw [abs_of_nonneg (norm_nonneg _)]; linarith [norm_nonneg g]⟩
    refine (m.mul_int a 1).norm.mono' (m.meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  have std : gau (1 : Mt r) = stdGaussian (Ev r) := multivariateGaussian_zero_one
  -- invariance
  have inv (i j : Fin (r + 1)) : ⟪e i, V⟫ = ⟪e j, V⟫ := by
    obtain ⟨O, hO⟩ := he.turn (Equiv.swap i j)
    have fix : O V = V := by
      have p : MeasurePreserving O (gau (1 : Mt r)) (gau 1) := by
        rw [std]; exact ⟨O.continuous.measurable, stdGaussian_map O⟩
      have q := p.integral_comp O.toHomeomorph.measurableEmbedding fun x : Ev r => f x • x
      rw [← hV] at q
      simp only [sf O _ hO] at q
      have := O.toContinuousLinearEquiv.integral_comp_comm (μ := gau (1 : Mt r)) fun x : Ev r => f x • x
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, map_smul] at this
      rw [q] at this
      exact this.symm
    have := O.inner_map_map (e i) V
    rw [fix, hO, Equiv.swap_apply_left] at this
    exact this.symm
  have z (i : Fin (r + 1)) : ⟪e i, V⟫ = 0 := by
    have s : ∑ j, ⟪e j, V⟫ = 0 := by rw [← sum_inner, he.sum, inner_zero_left]
    simp only [inv _ i] at s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    exact (mul_eq_zero.mp s).resolve_left (by positivity)
  have res := he.resolve V
  simp only [z, zero_smul, Finset.sum_const_zero] at res
  have r0 := he.pos
  exact ((smul_eq_zero.mp res.symm).resolve_left (by positivity))

theorem bow_first (he : Simplex r e) (h : Lip L f) (sf : Sym e f) : bow f 1 = 0 := by
  have z := first_zero he h sf
  have m := h.mild
  have k (I : Fin 1 → Fin r) : (moment (fun x : Fin r → ℝ => f (toLp 2 x)) I).re = 0 := by
    rw [moment_one I h]
    have iv : Integrable (fun x : Ev r => f x • x) (gau (1 : Mt r)) := by
      have a : Mild 1 fun g : Ev r => ‖g‖ := ⟨by fun_prop, fun g => by rw [abs_of_nonneg (norm_nonneg _)]; linarith [norm_nonneg g]⟩
      refine (m.mul_int a 1).norm.mono' (m.meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
      rw [norm_smul, norm_mul, norm_norm]
    have := (EuclideanSpace.proj (𝕜 := ℝ) (I 0) : Ev r →L[ℝ] ℝ).integral_comp_comm iv
    rw [z, map_zero] at this
    exact this
  rw [bow, coef]
  simp [k]

/-- **The curve of a centered symmetric Lipschitz function.** -/
theorem bow_curve (he : Simplex r e) (h : Lip L f) (sf : Sym e f) (m0 : mean f = 0) : Curve (bow f) where
  nonneg := bow_nonneg f
  zero := by rw [bow_zero h.mild, m0]; norm_num
  one := bow_first he h sf
  slope := (bow_slope h).1
end GaussianCenters
#print axioms GaussianCenters.bow_curve
#print axioms GaussianCenters.bow_ser
