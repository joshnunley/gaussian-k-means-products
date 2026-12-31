import FiveCover
/-! **The mean of the modulus** of a process with Gaussian tails on a finite dimensional set. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {E Ω : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Set E} {X : Ω → E → ℝ} {N : ℕ} {r L : ℝ}

theorem good_meas (mX : ∀ x, Measurable fun ω => X ω x) (S T : Finset E) (r B : ℝ) : MeasurableSet {ω | Cover.Good (X ω) S T r B} := by
  have e : {ω | Cover.Good (X ω) S T r B} = ⋂ x ∈ S, ⋂ y ∈ T, {ω | dist x y ≤ r → |X ω x - X ω y| ≤ r * B} := by
    ext ω; simp only [Cover.Good, mem_ofPred_eq, mem_iInter]
  rw [e]
  refine Finset.measurableSet_biInter _ fun x _ => Finset.measurableSet_biInter _ fun y _ => ?_
  by_cases h : dist x y ≤ r
  · simp only [h, true_imp_iff]
    exact measurableSet_le ((mX x).sub (mX y)).abs measurable_const
  · simp [h]

theorem checks_meas (mX : ∀ x, Measurable fun ω => X ω x) (S : ℕ → Finset E) (r L : ℝ) : MeasurableSet {ω | Cover.Checks S (X ω) r L} := by
  have e : {ω | Cover.Checks S (X ω) r L} = {ω | Cover.Good (X ω) (S 0) (S 0) (3 * Cover.rad r 0) (Cover.scale L 0)} ∩ ⋂ i, {ω | Cover.Good (X ω) (S i) (S (i + 1)) (3 * Cover.rad r i) (Cover.scale L i)} := by
    ext ω; simp only [Cover.Checks, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  exact (good_meas mX _ _ _ _).inter (MeasurableSet.iInter fun i => good_meas mX _ _ _ _)

/-- **A bound on the modulus with a bounded mean.** -/
theorem modulus_mean (ha : ∀ x ∈ A, ‖x‖ ≤ 1) (cX : ∀ ω, Continuous (X ω)) (mX : ∀ x, Measurable fun ω => X ω x) (hN : Module.finrank ℝ E = N) (N0 : 0 < N) (h : Cover.Tails X A μ N)
    (hr : 0 < r) (hu : r ≤ 1) (hL : 1 ≤ L) (hl : 3 / r ≤ Real.exp (L ^ 2)) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ ω, 0 ≤ g ω) ∧ ∫ ω, g ω ∂μ ≤ 108 * r * (L + 6) ∧ ∀ᵐ ω ∂μ, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r → |X ω x - X ω y| ≤ g ω := by
  classical
  have net (i : ℕ) : ∃ S : Finset E, Cover.Net A (Cover.rad r i) N S := by
    rw [← hN]
    exact Cover.net_exists (Measure.addHaar : Measure E) (Cover.rad_pos hr i) ((Cover.rad_le hr i).trans hu) ha
  choose S hS using net
  let s (j : ℕ) : Set Ω := {ω | ¬Cover.Checks S (X ω) r (L + j)}
  have ms (j : ℕ) : MeasurableSet (s j) := (checks_meas mX S r (L + j)).compl
  have ps (j : ℕ) : μ (s j) ≤ ENNReal.ofReal (6 * (1 / 2) ^ (j + 1)) := by
    have Lj : L ≤ L + j := le_add_of_nonneg_right (Nat.cast_nonneg j)
    have f := Cover.failure N0 h hr (hL.trans Lj) (hl.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) Lj 2))) hS
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr (f.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    have n1 : (1:ℝ) ≤ N := by exact_mod_cast N0
    have q : ((j:ℝ) + 1) ≤ (L + j) ^ 2 * N := by
      have a : (j:ℝ) + 1 ≤ L + j := by linarith
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [sq_nonneg (L + j)]
    calc Real.exp (-(L + j) ^ 2 * N) ≤ Real.exp (-((j:ℝ) + 1)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-1) ^ (j + 1) := by rw [← Real.exp_nat_mul]; push_cast; congr 1; ring
      _ ≤ (1 / 2) ^ (j + 1) := by
        refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  let G (ω : Ω) : ℝ≥0∞ := ∑' j, (s j).indicator 1 ω
  have mG : Measurable G := Measurable.tsum fun j => measurable_one.indicator (ms j)
  have iG : ∫⁻ ω, G ω ∂μ ≤ ENNReal.ofReal 6 := by
    have hs : HasSum (fun j : ℕ => 6 * (1 / 2 : ℝ) ^ (j + 1)) 6 := by
      have := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)).mul_left 3
      have e : (3:ℝ) * (1 - 1 / 2)⁻¹ = 6 := by norm_num
      rw [e] at this
      refine this.congr_fun fun j => ?_
      rw [pow_succ]; ring
    rw [lintegral_tsum fun j => (measurable_one.indicator (ms j)).aemeasurable, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs.summable]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [lintegral_indicator_one (ms j)]
    exact ps j
  have fG : ∫⁻ ω, G ω ∂μ ≠ ∞ := (iG.trans_lt ENNReal.ofReal_lt_top).ne
  have jG : Integrable (fun ω => (G ω).toReal) μ := integrable_toReal_of_lintegral_ne_top mG.aemeasurable fG
  refine ⟨fun ω => 108 * r * (L + (G ω).toReal), ((integrable_const L).add jG).const_mul _, fun ω => ?_, ?_, ?_⟩
  · have := ENNReal.toReal_nonneg (a := G ω); positivity
  · rw [integral_const_mul, integral_add (integrable_const L) jG, integral_toReal mG.aemeasurable (ae_lt_top mG fG)]
    simp only [integral_const, probReal_univ, one_smul]
    have : (∫⁻ ω, G ω ∂μ).toReal ≤ 6 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top iG
      rwa [ENNReal.toReal_ofReal (by norm_num)] at this
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · filter_upwards [ae_lt_top mG fG] with ω hω x hx y hy hxy
    have ex : ∃ j, Cover.Checks S (X ω) r (L + (j:ℕ)) := by
      by_contra no
      push Not at no
      have : G ω = ∞ := by
        have e (j : ℕ) : (s j).indicator (1 : Ω → ℝ≥0∞) ω = 1 := indicator_of_mem (show ω ∈ s j from no j) _
        simp only [G, e]
        exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      exact hω.ne this
    set j := Nat.find ex with hj
    have good : Cover.Checks S (X ω) r (L + (j:ℕ)) := Nat.find_spec ex
    have bad (i : ℕ) (hi : i < j) : ω ∈ s i := Nat.find_min ex hi
    have le : (j : ℝ≥0∞) ≤ G ω := by
      have := ENNReal.sum_le_tsum (f := fun j => (s j).indicator (1 : Ω → ℝ≥0∞) ω) (Finset.range j)
      rw [Finset.sum_congr rfl fun i hi => indicator_of_mem (bad i (Finset.mem_range.mp hi)) _] at this
      simpa using this
    have le' : (j:ℝ) ≤ (G ω).toReal := by
      have := ENNReal.toReal_mono hω.ne le
      rwa [ENNReal.toReal_natCast] at this
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    have m := Cover.modulus hr (show 1 ≤ L + (j:ℕ) by linarith) good (cX ω) hS x hx y hy hxy
    exact m.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- A radius for a given bound. -/
theorem exists_radius {τ : ℝ} (hτ : 0 < τ) : ∃ r L : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ L ∧ 3 / r ≤ Real.exp (L ^ 2) ∧ 108 * r * (L + 6) ≤ τ := by
  have c1 : Tendsto (fun r : ℝ => 108 * (√(3 * r) + 6 * r)) (𝓝[>] 0) (𝓝 (108 * (√(3 * 0) + 6 * 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have e : (108 * (√(3 * 0) + 6 * 0) : ℝ) = 0 := by simp
  rw [e] at c1
  obtain ⟨r, h1, h2, h3⟩ := ((c1.eventually (ge_mem_nhds hτ)).and (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have q : 1 ≤ 3 / r := (one_le_div h2).mpr (by linarith)
  refine ⟨r, √(3 / r), h2, h3, Real.one_le_sqrt.mpr q, ?_, le_trans (le_of_eq ?_) h1⟩
  · rw [Real.sq_sqrt (by positivity)]; linarith [Real.add_one_le_exp (3 / r)]
  · have : r * √(3 / r) = √(3 * r) := by
      rw [← Real.sqrt_sq h2.le, ← Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq h2.le]
      congr 1; field_simp
    rw [mul_add, mul_assoc, this]; ring
end GaussianCenters
#print axioms GaussianCenters.modulus_mean
#print axioms GaussianCenters.exists_radius
