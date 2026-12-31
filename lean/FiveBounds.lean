import FiveTouch
import FiveShort
/-! **The limit value** lies between the mean of the maximum and `√r`; Lemma 6 in terms of the optimal profile. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

theorem clue_one (h : Simplex r e) : clue e 1 = 1 := by
  rw [clue_agree h]
  simp only [agree_one]
  rw [← integral_finsetSum _ fun i _ => ?_]
  · have : ∀ x : Ev r, ∑ i, ballot e (axis i) x ^ 2 = 1 := fun x => by
      have := win_norm h x
      have n := EuclideanSpace.real_norm_sq_eq (win e x)
      rw [this, one_pow] at n
      rw [n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ballot, axis, EuclideanSpace.inner_single_left]
    simp only [this]; simp
  · exact (ballot_within h (axis i)).sq.int _

/-- The total of the coefficients of the gradient is at most one. -/
theorem slope_one (h : Simplex r e) : ser (up (chi e)) 1 ≤ 1 := by
  have cu := chi_curve h
  have c := ser_cont (up_nonneg cu.nonneg) cu.slope 1 ⟨zero_le_one, le_rfl⟩
  have l : Tendsto (ser (up (chi e))) (𝓝[Ico 0 1] 1) (𝓝 (ser (up (chi e)) 1)) := c.mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
  have : (𝓝[Ico (0:ℝ) 1] 1).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  refine le_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← clue_slope h hs, ← clue_one h]
  have := clue_mono h hs.1 hs.2.le le_rfl
  rwa [one_smul] at this

theorem unit_words {m : ℕ} (I : Fin 1 → Fin m) (x : Fin m → ℝ) : ∏ i, herm (freq I i) (x i) = x (I 0) := by
  have a (i) : freq I i = if I 0 = i then 1 else 0 := by rw [freq, Finset.card_filter, Fin.sum_univ_one]
  rw [Finset.prod_eq_single (I 0)]
  · rw [a, if_pos rfl, herm_one]
  · intro i _ hi; rw [a, if_neg (Ne.symm hi), herm_zero]
  · exact fun k => absurd (Finset.mem_univ _) k

/-- **The second derivative at zero** is `a²/r`. -/
theorem bend_start (h : Simplex r e) : up (up (chi e)) 0 = mean (top e) ^ 2 / r := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have a : up (up (chi e)) 0 = clues e 1 := by rw [clues_up h]; simp [up]
  rw [a, clues]
  have b (i : Fin r) : bow (ballot e (axis i)) 1 = (mean (top e) / r) ^ 2 := by
    have q (I : Fin 1 → Fin r) : (moment (fun x : Fin r → ℝ => ballot e (axis i) (toLp 2 x)) I).re = mean (top e) / r * if i = I 0 then 1 else 0 := by
      rw [moment_herm (mild_flat ((ballot_within h (axis i)).mild))]
      have t := tilt2_eq h (axis i) (axis (I 0))
      have eq : gau (1 : Mt r) = (gauss (Fin r)).map (toLp 2) := by rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one]
      have im := integral_map (μ := gauss (Fin r)) (φ := (toLp 2 : (Fin r → ℝ) → Ev r)) (PiLp.continuous_toLp 2 _).measurable.aemeasurable (f := fun y : Ev r => ballot e (axis i) y * ⟪axis (I 0), y⟫) (by
        rw [← eq]; exact (tilt2_int h _ _).aestronglyMeasurable)
      rw [← eq] at im
      rw [tilt2, im] at t
      simp only [unit_words]
      rw [show (if i = I 0 then (1:ℝ) else 0) = ⟪axis i, axis (I 0)⟫ by simp [axis, EuclideanSpace.inner_single_left], ← t]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [axis, EuclideanSpace.inner_single_left]
    rw [bow, coef]
    simp only [q]
    have su : ∑ I : Fin 1 → Fin r, (mean (top e) / r * if i = I 0 then 1 else 0) ^ 2 = ∑ j : Fin r, (mean (top e) / r * if i = j then 1 else 0) ^ 2 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin r)) _ _ fun I => rfl
    rw [su, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · exact fun k => absurd (Finset.mem_univ _) k
  simp only [b]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The limit is at most `√r`.** -/
theorem crown_le (h : Simplex r e) : crown e ≤ √r := by
  have cu := chi_curve h
  have a := width_le cu const_good
  have b : energy (chi e) (fun _ => 1) ≤ 1 := by
    unfold energy
    have i := ser_int (up_nonneg cu.nonneg) cu.slope le_rfl zero_le_one le_rfl
    simp only [mul_one, inv_one]
    rw [intervalIntegral.integral_add i.1 intervalIntegrable_const, i.2, cu.slope_zero, intervalIntegral.integral_const]
    have := slope_one h
    simp only [smul_eq_mul]; linarith
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (a.trans b)

/-- **The limit is at least the mean of the maximum.** -/
theorem crown_ge (h : Simplex r e) : mean (top e) ≤ crown e := by
  have cu := chi_curve h
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  obtain ⟨a0, -, -⟩ := pop_best h
  have w : mean (top e) / √r ≤ width (chi e) := by
    refine le_csInf ⟨_, _, const_good, rfl⟩ ?_
    rintro _ ⟨b, hb, rfl⟩
    have k := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (intervalIntegrable_const (c := 2 * (mean (top e) / √r))) (hb.int cu) fun s hs => by
      have p := hb.pos s ⟨hs.1.le, hs.2⟩
      have q := cu.bend_ge hs.1.le hs.2
      have q' : mean (top e) ^ 2 / r ≤ ser (up (up (chi e))) s := by
        rw [bend_start h] at q
        have := mul_nonneg (up_nonneg (up_nonneg cu.nonneg) 1) hs.1.le
        linarith
      have sq : (mean (top e) / √r) ^ 2 = mean (top e) ^ 2 / r := by rw [div_pow, Real.sq_sqrt r0.le]
      have x := mul_le_mul_of_nonneg_right q' p.le
      rw [← sq] at x
      have y : 2 * (mean (top e) / √r) ≤ (mean (top e) / √r) ^ 2 * b s + (b s)⁻¹ := by
        have : 0 ≤ (mean (top e) / √r * b s - 1) ^ 2 * (b s)⁻¹ := by positivity
        have e' : (mean (top e) / √r * b s - 1) ^ 2 * (b s)⁻¹ = (mean (top e) / √r) ^ 2 * b s + (b s)⁻¹ - 2 * (mean (top e) / √r) := by field_simp; ring
        linarith
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at k
    unfold energy; linarith
  have s0 : 0 < √(r:ℝ) := Real.sqrt_pos.mpr r0
  rw [div_le_iff₀ s0] at w
  rw [crown]; linarith

/-- The total of the curve is positive. -/
theorem chi_pos (h : Simplex r e) : 0 < ser (chi e) 1 := by
  have cu := chi_curve h
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  obtain ⟨a0, -, -⟩ := pop_best h
  have p : 0 < chi e 2 := by
    have := bend_start h
    have q : 0 < up (up (chi e)) 0 := by rw [this]; positivity
    simp only [up] at q
    norm_num at q; exact q
  have s : Summable fun i => chi e i * (1:ℝ) ^ i := by simpa using cu.summable
  exact lt_of_lt_of_le (by simpa using p) (s.le_tsum 2 fun i _ => mul_nonneg (cu.nonneg i) (by positivity))

/-- **The optimal profile of the curve of the maximum exists.** -/
theorem exists_profile (h : Simplex r e) : ∃ P, Optimal (chi e) P := by
  obtain ⟨P, g, l⟩ := exists_optimal (chi_curve h) (chi_pos h)
  exact ⟨P, g, l⟩

/-- **Lemma 6.** If the optimal profile starts below `1/√h₀`, the second assertion of Theorem 1 holds. -/
theorem low_costly (h : Simplex r e) {P : ℝ → ℝ} (hP : Optimal (chi e) P) (low : P 0 < 1 / √(ser (up (up (chi e))) 0)) : Costly e := by
  have P0 : 0 < P 0 := hP.pos 0 ⟨le_rfl, one_pos⟩
  refine gap_costly h ⟨P 0, P0, ?_, fun δ hδ => ⟨P, hP.toGood, by rw [hP.least]; linarith, le_rfl⟩⟩
  have n := (chi_curve h).bend_nonneg le_rfl
  have s0 : 0 < √(ser (up (up (chi e))) 0) := by
    rcases (Real.sqrt_nonneg (ser (up (up (chi e))) 0)).lt_or_eq with a | a
    · exact a
    · rw [← a, div_zero] at low; linarith
  rw [lt_div_iff₀ s0] at low
  have : (P 0 * √(ser (up (up (chi e))) 0)) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ low (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt n, one_pow] at this
  rw [bend0]; linarith

theorem below_costly (h : Simplex r e) (low : ∀ P, Optimal (chi e) P → up (up (chi e)) 0 * P 0 ^ 2 < 1) : Costly e := by
  obtain ⟨P, hP⟩ := exists_profile h
  refine gap_costly h ⟨P 0, hP.pos 0 ⟨le_rfl, one_pos⟩, ?_, fun δ hδ => ⟨P, hP.toGood, by rw [hP.least]; linarith, le_rfl⟩⟩
  rw [bend0, ser_zero]; exact low P hP
end GaussianCenters
#print axioms GaussianCenters.crown_ge
#print axioms GaussianCenters.low_costly
#print axioms GaussianCenters.exists_profile
#print axioms GaussianCenters.crown_le
#print axioms GaussianCenters.bend_start
