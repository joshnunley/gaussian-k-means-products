import FivePress
/-! **The limit for rows much more numerous than the dimension.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} [Nonempty (Fin r)] {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ}

/-- Rows whose number is of the order of the dimension, along a sequence. -/
theorem mid_rows (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Tame L B (onScores F y)) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0)
    {α κ : ℝ} (hα : 1 ≤ α) {ε : ℝ} (hε : 0 < ε) (near : ∀ α' ≥ α, |infimum (fun y x => (√α')⁻¹ * F y x) ν α' - κ| < ε)
    {m d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (h1 : ∀ᶠ k in atTop, α * d k ≤ m k ∧ (m k : ℝ) ≤ 2 * α * d k)
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, ∀ [MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)], Rotation.Invariant ((ρ k).map fr)) :
    ∀ᶠ k in atTop, |press F ν (ρ k) (m k) √((d k : ℝ) / m k) / d k - κ| < 2 * ε := by
  let mM (N : ℕ) : MeasurableSpace (Matrix (Fin N) (Fin r) ℝ) := borel _
  have bM (N : ℕ) : BorelSpace (Matrix (Fin N) (Fin r) ℝ) := ⟨rfl⟩
  have hB (y : Y) (x : Fin r → ℝ) : |F y x| ≤ B := (hF y).bdd (toLp 2 x)
  obtain ⟨y₀⟩ : Nonempty Y := ν.nonempty_of_neZero
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB y₀ 0)
  by_contra bad
  obtain ⟨φ, hφ, bad'⟩ := extraction_of_frequently_atTop ((not_eventually.mp bad).and_eventually (h1.and ((hd.eventually_ge_atTop r).and (hd.eventually_gt_atTop 0))))
  obtain ⟨α', hα', ψ, hψ, lim⟩ := isCompact_Icc.tendsto_subseq (x := fun j => (m (φ j) : ℝ) / d (φ j)) (s := Icc α (2 * α)) fun j => by
    obtain ⟨-, ⟨a, b⟩, -, c⟩ := bad' j
    have c' : (0:ℝ) < d (φ j) := Nat.cast_pos.mpr c
    exact ⟨(le_div_iff₀ c').mpr a, (div_le_iff₀ c').mpr b⟩
  have a0 : 0 < α' := by have := hα'.1; linarith
  let χ (j : ℕ) := φ (ψ j)
  have hχ : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hF' (y : Y) : Tame ((√α')⁻¹ * L) ((√α')⁻¹ * B) (onScores (fun y x => (√α')⁻¹ * F y x) y) := tame_scale (hF y) (by positivity)
  have pm (j : ℕ) : IsProbabilityMeasure ((ρ (χ j)).map fr) := Measure.isProbabilityMeasure_map fr_embed.measurable.aemeasurable
  have mF' : Measurable (Function.uncurry fun (y : Y) x => (√α')⁻¹ * F y x) := mF.const_mul _
  have p := Projection.Gibbs.pressure_mean (ν := ν) (σ := fun j => (ρ (χ j)).map fr) mF' hF' (hd.comp hχ) lim fun j => inv _
  have e : ∀ᶠ j in atTop, |press F ν (ρ (χ j)) (m (χ j)) (√α')⁻¹ / d (χ j) - infimum (fun y x => (√α')⁻¹ * F y x) ν α'| < ε / 2 := by
    refine ((Metric.tendsto_nhds.mp p) (ε / 2) (by positivity)).mono fun j hj => ?_
    rw [Real.dist_eq] at hj
    rwa [press_logpart (bad' (ψ j)).2.2.1 mF hB cen]
  have s : Tendsto (fun j => (m (χ j) : ℝ) / d (χ j) * (|√((d (χ j) : ℝ) / m (χ j)) - (√α')⁻¹| * B)) atTop (𝓝 0) := by
    have q : Tendsto (fun j => √((d (χ j) : ℝ) / m (χ j))) atTop (𝓝 (√α')⁻¹) := by
      have := (Real.continuous_sqrt.tendsto _).comp (lim.inv₀ a0.ne')
      rw [← Real.sqrt_inv]
      refine this.congr fun j => ?_
      simp only [Function.comp_apply, inv_div]; rfl
    have q2 := ((q.sub_const (√α')⁻¹).abs).mul_const B
    rw [sub_self, abs_zero, zero_mul] at q2
    have := lim.mul q2
    rwa [mul_zero] at this
  obtain ⟨j, h3, h4⟩ := (e.and (s.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))).exists
  have b := bad' (ψ j)
  have dp : (0:ℝ) < d (χ j) := Nat.cast_pos.mpr b.2.2.2
  have n1 := press_near (ν := ν) (ρ := ρ (χ j)) b.2.2.1 mF hB cen (m (χ j)) √((d (χ j) : ℝ) / m (χ j)) (√α')⁻¹
  have n2 : |press F ν (ρ (χ j)) (m (χ j)) √((d (χ j) : ℝ) / m (χ j)) / d (χ j) - press F ν (ρ (χ j)) (m (χ j)) (√α')⁻¹ / d (χ j)| < ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos dp]
    refine lt_of_le_of_lt ((div_le_div_of_nonneg_right n1 dp.le).trans_eq ?_) h4
    ring
  have n3 := near α' hα'.1
  have := b.1
  apply this
  have t1 := abs_lt.mp h3
  have t2 := abs_lt.mp n2
  have t3 := abs_lt.mp n3
  change |press F ν (ρ (χ j)) (m (χ j)) √((d (χ j) : ℝ) / m (χ j)) / d (χ j) - κ| < 2 * ε
  rw [abs_lt]; constructor <;> linarith

/-- The numbers in the merging of rows. -/
theorem merge_sizes {A D M N J q s s' B : ℝ} (A1 : 1 ≤ A) (D0 : 0 < D) (AM : A * D ≤ M) (M1 : 1 ≤ M) (N0 : 0 < N) (J0 : 0 < J) (hN : J * M + q = N) (q0 : 0 ≤ q) (qJ : q ≤ J) (hs : s ^ 2 = J) (s0 : 0 ≤ s) (s1 : 0 ≤ s') (B0 : 0 ≤ B) :
    s * √(D / N) ≤ √(D / M) ∧ √(D / M) ≤ 1 / √A ∧ q * (√(D / N) * B) ^ 2 ≤ B ^ 2 ∧
      108 * M * ((s * (√(D / N) * B)) ^ 3 - s' * (√(D / N) * B) ^ 3) ≤ D * (108 * B ^ 3 / √A) ∧ M * (|s * √(D / N) - √(D / M)| * B) ≤ B := by
  have M0 : 0 < M := by linarith
  have A0 : 0 < A := by linarith
  have a0 : 0 ≤ √(D / N) := Real.sqrt_nonneg _
  have b0 : 0 < √(D / M) := Real.sqrt_pos.mpr (by positivity)
  have asq : √(D / N) ^ 2 = D / N := Real.sq_sqrt (by positivity)
  have bsq : √(D / M) ^ 2 = D / M := Real.sq_sqrt (by positivity)
  set a := √(D / N)
  set b := √(D / M)
  have t1 : J * M ≤ N := by linarith
  have z1 : (s * a) ^ 2 = J * (D / N) := by rw [mul_pow, hs, asq]
  have w0 : s * a ≤ b := by
    refine le_of_sq_le_sq ?_ b0.le
    rw [z1, bsq, mul_div_assoc', div_le_div_iff₀ N0 M0]
    nlinarith
  have w1 : b ≤ 1 / √A := by
    have : 1 / √A = √(1 / A) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [this]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ M0 A0]; linarith
  have b1 : b ≤ 1 := w1.trans (by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.mpr A1)
  have DM : D ≤ M := le_trans (le_mul_of_one_le_left D0.le A1) AM
  refine ⟨w0, w1, ?_, ?_, ?_⟩
  · rw [mul_pow, asq]
    have : q * (D / N * B ^ 2) = (q * D / N) * B ^ 2 := by ring
    rw [this]
    refine mul_le_of_le_one_left (sq_nonneg B) ?_
    rw [div_le_one N0]
    exact le_trans (mul_le_mul qJ DM D0.le J0.le) t1
  · have w3 : s * (a * B) ≤ b * B := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w0 B0
    have x1 : (s * (a * B)) ^ 3 ≤ (b * B) ^ 3 := pow_le_pow_left₀ (by positivity) w3 3
    have x2 : 0 ≤ s' * (a * B) ^ 3 := by positivity
    have x3 : M * (b * B) ^ 3 = D * (b * B ^ 3) := by
      have : (b * B) ^ 3 = b ^ 2 * (b * B ^ 3) := by ring
      rw [this, bsq]; field_simp
    have x4 : D * (b * B ^ 3) ≤ D * (1 / √A * B ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w1 (by positivity)) D0.le
    calc _ ≤ 108 * M * (b * B) ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 108 * (D * (b * B ^ 3)) := by rw [mul_assoc, x3]
      _ ≤ 108 * (D * (1 / √A * B ^ 3)) := by linarith
      _ = _ := by ring
  · have y0 : 0 ≤ s * a := by positivity
    have z3 : (b ^ 2 - (s * a) ^ 2) * M ≤ b ^ 2 := by
      rw [z1, bsq]
      have : (D / M - J * (D / N)) * M = D * (N - J * M) / N := by field_simp
      rw [this, div_le_div_iff₀ N0 M0]
      have e : N - J * M = q := by linarith
      have h1 : q * M ≤ N := le_trans (mul_le_mul_of_nonneg_right qJ M0.le) t1
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 D0.le
      linarith
    have z4 : (b - s * a) * M * b ≤ b * b := by
      have : 0 ≤ (b - s * a) * M * (s * a) := mul_nonneg (mul_nonneg (sub_nonneg.mpr w0) M0.le) y0
      have e : (b ^ 2 - (s * a) ^ 2) * M = (b - s * a) * M * b + (b - s * a) * M * (s * a) := by ring
      rw [e] at z3; rw [← sq b]; linarith
    have y1 : (b - s * a) * M ≤ 1 := (le_of_mul_le_mul_right z4 b0).trans b1
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr w0)]
    have := mul_le_mul_of_nonneg_right y1 B0
    linarith

/-- **The limit for many rows.** Rows of a bounded centered Lipschitz potential of size `√(d/n)`,
with `n/d` tending to infinity. -/
theorem many_rows (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Tame L B (onScores F y)) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0)
    {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop)
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, ∀ [MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)], Rotation.Invariant ((ρ k).map fr)) :
    Tendsto (fun k => press F ν (ρ k) (n k) √((d k : ℝ) / n k) / d k) atTop (𝓝 (cold (total F ν))) := by
  have hB (y : Y) (x : Fin r → ℝ) : |F y x| ≤ B := (hF y).bdd (toLp 2 x)
  obtain ⟨y₀⟩ : Nonempty Y := ν.nonempty_of_neZero
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB y₀ 0)
  rw [Metric.tendsto_atTop']
  intro ε hε
  have sm (C : ℝ) : Tendsto (fun α : ℝ => C / √α) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have lim := Metric.tendsto_nhds.mp (cold_limit (ν := ν) mF hF cen) (ε / 8) (by positivity)
  obtain ⟨α₀, h0⟩ := eventually_atTop.mp (lim.and (((sm B).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num))).and ((sm (108 * B ^ 3)).eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)))))
  obtain ⟨A, hA⟩ := exists_nat_ge (max α₀ 1)
  have A1 : (1:ℝ) ≤ A := (le_max_right _ _).trans hA
  have A0 : 0 < A := by have : (0:ℝ) < A := by linarith
                        exact_mod_cast this
  have near (α' : ℝ) (h : α' ≥ A) : |infimum (fun y x => (√α')⁻¹ * F y x) ν α' - cold (total F ν)| < ε / 8 := by
    have := (h0 α' ((le_max_left _ _).trans (hA.trans h))).1
    rwa [Real.dist_eq] at this
  obtain ⟨-, hs1, hs2⟩ := h0 A ((le_max_left _ _).trans hA)
  let j (k : ℕ) := Nat.log 2 (n k / (A * d k))
  let m (k : ℕ) := n k / 2 ^ j k
  have good : ∀ᶠ k in atTop, 0 < d k ∧ A * d k ≤ n k := by
    filter_upwards [hd.eventually_gt_atTop 0, hn.eventually_ge_atTop (A:ℝ)] with k h1 h2
    refine ⟨h1, ?_⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr h1)] at h2
    exact_mod_cast h2
  have size (k : ℕ) (h1 : 0 < d k) (h2 : A * d k ≤ n k) : A * d k ≤ m k ∧ m k ≤ 2 * (A * d k) := by
    have p : 0 < A * d k := Nat.mul_pos A0 h1
    have q : n k / (A * d k) ≠ 0 := (Nat.div_pos h2 p).ne'
    have a := Nat.pow_log_le_self 2 q
    have b := Nat.lt_pow_succ_log_self (b := 2) one_lt_two (n k / (A * d k))
    have a' : 2 ^ j k * (A * d k) ≤ n k := (Nat.le_div_iff_mul_le p).mp a
    have b' : n k < 2 ^ (j k + 1) * (A * d k) := (Nat.div_lt_iff_lt_mul p).mp b
    refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm]), ?_⟩
    refine (Nat.div_lt_of_lt_mul ?_).le
    calc n k < 2 ^ (j k + 1) * (A * d k) := b'
      _ = 2 ^ j k * (2 * (A * d k)) := by ring
  have mid := mid_rows mF hF cen A1 (show 0 < ε / 8 by positivity) near hd (good.mono fun k hk => by
    obtain ⟨a, b⟩ := size k hk.1 hk.2
    constructor
    · exact_mod_cast a
    · have : ((m k : ℕ) : ℝ) ≤ ((2 * (A * d k) : ℕ) : ℝ) := by exact_mod_cast b
      push_cast at this; linarith) ρ inv
  have dlim : Tendsto (fun k => (B ^ 2 + B) / (d k : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (mid.and (good.and ((hd.eventually_ge_atTop r).and (dlim.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity))))))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨g1, ⟨g2, g3⟩, g4, g5⟩ := hK k hk.le
  obtain ⟨s1, s2⟩ := size k g2 g3
  have R := rowval_row (ν := ν) g4 mF hB cen
  -- real versions of the sizes
  have dp : (0:ℝ) < d k := Nat.cast_pos.mpr g2
  have mA : (A:ℝ) * d k ≤ m k := by exact_mod_cast s1
  have mp : (0:ℝ) < m k := lt_of_lt_of_le (by positivity) mA
  have np : (0:ℝ) < n k := lt_of_lt_of_le (by positivity) (show (A:ℝ) * d k ≤ n k by exact_mod_cast g3)
  have m1 : (1:ℝ) ≤ m k := by exact_mod_cast (show 0 < m k by exact_mod_cast mp)
  set J : ℝ := 2 ^ j k with hJ
  have J0 : 0 < J := by positivity
  have t1 : J * m k ≤ n k := by
    have := Nat.mul_div_le (n k) (2 ^ j k); have : ((2 ^ j k * m k : ℕ) : ℝ) ≤ n k := by exact_mod_cast this
    push_cast at this; exact this
  set q := n k % 2 ^ j k with hq
  have t2 : n k = 2 ^ j k * m k + q := (Nat.div_add_mod _ _).symm
  have t3 : (q:ℝ) ≤ J := by
    have := (Nat.mod_lt (n k) (show 0 < 2 ^ j k by positivity)).le
    have : ((q:ℕ):ℝ) ≤ ((2 ^ j k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have t4 : J * m k + q = n k := by rw [hJ]; exact_mod_cast t2.symm
  have t5 : (√(2:ℝ) ^ j k) ^ 2 = J := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
  obtain ⟨w0, w1, f1, f2, f3⟩ := merge_sizes (s' := √2 ^ (2 * j k)) A1 dp mA m1 np J0 t4 (Nat.cast_nonneg q) t3 t5 (by positivity) (by positivity) B0
  set a := √((d k : ℝ) / n k) with ha
  set b := √((d k : ℝ) / m k) with hb
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have w2 : b * B ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_right w1 B0
    have e : 1 / √(A:ℝ) * B = B / √(A:ℝ) := by ring
    rw [e] at this; exact this.trans hs1.le
  have w3 : √2 ^ j k * (a * B) ≤ b * B := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right w0 B0
  have one : 1 ≤ √(2:ℝ) ^ j k := one_le_pow₀ (Real.one_le_sqrt.mpr one_le_two)
  have w4 : a * B ≤ 1 / 8 := (le_mul_of_one_le_left (mul_nonneg a0 B0) one).trans (w3.trans w2)
  -- the three steps
  have e1 := R.list_extra (σ := ρ k) a0 B0 w4 (w := fun _ => 0) measurable_const (C := 0) (fun _ => by simp) (2 ^ j k * m k) q
  rw [← t2] at e1
  have e2 := R.list_halves (σ := ρ k) (w := fun _ => 0) measurable_const (C := 0) (fun _ => by simp) B0 (m k) (j k) a0 (w3.trans w2)
  have e3 := press_near (ν := ν) (ρ := ρ k) g4 mF hB cen (m k) (√2 ^ j k * a) b
  change |press F ν (ρ k) (n k) a - press F ν (ρ k) (2 ^ j k * m k) a| ≤ _ at e1
  change |press F ν (ρ k) (2 ^ j k * m k) a - press F ν (ρ k) (m k) (√2 ^ j k * a)| ≤ _ at e2
  have tot : |press F ν (ρ k) (n k) a - press F ν (ρ k) (m k) b| ≤ B ^ 2 + d k * (108 * B ^ 3 / √(A:ℝ)) + B := by
    refine (abs_sub_le _ (press F ν (ρ k) (2 ^ j k * m k) a) _).trans ?_
    refine (add_le_add (e1.trans f1) ((abs_sub_le _ (press F ν (ρ k) (m k) (√2 ^ j k * a)) _).trans (add_le_add (e2.trans f2) (e3.trans f3)))).trans_eq ?_
    ring
  have tot' : |press F ν (ρ k) (n k) a / d k - press F ν (ρ k) (m k) b / d k| < ε / 4 := by
    rw [← sub_div, abs_div, abs_of_pos dp]
    refine (div_le_div_of_nonneg_right tot dp.le).trans_lt ?_
    have : (B ^ 2 + d k * (108 * B ^ 3 / √(A:ℝ)) + B) / d k = (B ^ 2 + B) / d k + 108 * B ^ 3 / √(A:ℝ) := by
      field_simp; ring
    rw [this]; linarith
  rw [Real.dist_eq]
  have u1 := abs_lt.mp tot'
  have u2 := abs_lt.mp g1
  change |press F ν (ρ k) (n k) a / d k - cold (total F ν)| < ε
  rw [abs_lt]; constructor <;> linarith
end GaussianCenters
#print axioms GaussianCenters.many_rows
