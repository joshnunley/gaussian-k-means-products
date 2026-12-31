import FiveBounds
/-! **From the simplex to independent coordinates**: the coefficients of the gradient through the events that coordinate `j` leads. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r m : ℕ} {e : Fin (r + 1) → Ev r} {s : ℝ}

/-- The coefficients of a power series are determined by its values. -/
theorem ser_unique : ∀ (n : ℕ) {a b : ℕ → ℝ}, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) → Summable a → Summable b → (∀ s ∈ Ioo (0:ℝ) 1, ser a s = ser b s) → a n = b n := by
  have start {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (sa : Summable a) (sb : Summable b) (eq : ∀ s ∈ Ioo (0:ℝ) 1, ser a s = ser b s) : a 0 = b 0 := by
    have ca : Tendsto (ser a) (𝓝[Ioo 0 1] 0) (𝓝 (ser a 0)) := (ser_cont ha sa 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have cb : Tendsto (ser b) (𝓝[Ioo 0 1] 0) (𝓝 (ser b 0)) := (ser_cont hb sb 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have : (𝓝[Ioo (0:ℝ) 1] 0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
    have u := tendsto_nhds_unique (ca.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using eq s hs)) cb
    rwa [ser_zero, ser_zero] at u
  have split {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (sa : Summable a) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ser a s = a 0 + s * ser (fun i => a (i + 1)) s := by
    have su : Summable fun i => a i * s ^ i := sa.of_nonneg_of_le (fun i => mul_nonneg (ha i) (pow_nonneg hs.1.le i)) fun i => mul_le_of_le_one_right (ha i) (pow_le_one₀ hs.1.le hs.2.le)
    rw [ser, su.tsum_eq_zero_add, pow_zero, mul_one, ser, ← tsum_mul_left]
    congr 1
    exact tsum_congr fun i => by rw [pow_succ]; ring
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    intro a b ha hb sa sb eq
    refine ih (a := fun i => a (i + 1)) (b := fun i => b (i + 1)) (fun i => ha _) (fun i => hb _) ((summable_nat_add_iff 1).mpr sa) ((summable_nat_add_iff 1).mpr sb) fun s hs => ?_
    have q := eq s hs
    rw [split ha sa hs, split hb sb hs, start ha hb sa sb eq] at q
    exact mul_left_cancel₀ hs.1.ne' (add_left_cancel q)

/-- The map from independent coordinates to the span of the simplex. -/
def drop (e : Fin (r + 1) → Ev r) (x : Ev (r + 1)) : Ev r := √((r:ℝ) / (r + 1)) • ∑ i, x i • e i

theorem drop_cont : Continuous (drop e) := by unfold drop; fun_prop
theorem drop_add (x y : Ev (r + 1)) : drop e (x + y) = drop e x + drop e y := by
  simp only [drop, PiLp.add_apply, add_smul, Finset.sum_add_distrib, smul_add]

/-- The adjoint map. -/
def rise (e : Fin (r + 1) → Ev r) (t : Ev r) : Ev (r + 1) := toLp 2 fun i => √((r:ℝ) / (r + 1)) * ⟪e i, t⟫

theorem drop_inner (x : Ev (r + 1)) (t : Ev r) : ⟪drop e x, t⟫ = ⟪x, rise e t⟫ := by
  rw [drop, inner_smul_left, sum_inner, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left]
  simp [rise]; ring

theorem rise_norm (h : Simplex r e) (t : Ev r) : ‖rise e t‖ ^ 2 = ‖t‖ ^ 2 := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have a : ∑ i, ⟪e i, t⟫ ^ 2 = (r + 1 : ℝ) / r * ‖t‖ ^ 2 := by
    have := congrArg (fun v => ⟪v, t⟫) (h.resolve t)
    simp only [sum_inner, inner_smul_left, real_inner_self_eq_norm_sq] at this
    simpa [pow_two] using this
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [rise, mul_pow]
  rw [← Finset.mul_sum, Real.sq_sqrt (by positivity), a]
  field_simp

theorem gau_drop (h : Simplex r e) (hs : 0 ≤ s) : (gau (s • 1 : Mt (r + 1))).map (drop e) = gau (s • 1 : Mt r) := by
  have p (n : ℕ) : (s • (1 : Mt n)).PosSemidef := PosSemidef.one.smul hs
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map drop_cont.measurable.aemeasurable (by fun_prop)]
  simp_rw [drop_inner]
  have q (n : ℕ) (v : Ev n) : v.ofLp ⬝ᵥ (s • (1 : Mt n)) *ᵥ v.ofLp = s * ‖v‖ ^ 2 := quad_scalar s v
  rw [← charFun_apply, charFun_multivariateGaussian (p _), charFun_multivariateGaussian (p _), q, q, rise_norm h]
  simp

/-- The agreement in independent coordinates. -/
theorem agree_drop (h : Simplex r e) {δ : ℝ} {f : Ev r → ℝ} (hf : Within δ f) (hs : s ∈ Icc (0:ℝ) 1) :
    agree (fun x => f (drop e x)) (s • 1) = agree f (s • 1) := by
  have c (n : ℕ) : (1 : Mt n) - s • 1 = (1 - s) • 1 := by rw [sub_smul, one_smul]
  have i (x : Ev (r + 1)) : ∫ g', f (drop e (x + g')) ∂gau (1 - s • (1 : Mt (r + 1))) = ∫ g', f (drop e x + g') ∂gau (1 - s • (1 : Mt r)) := by
    rw [c, c, ← gau_drop h (sub_nonneg.mpr hs.2), integral_map drop_cont.measurable.aemeasurable (hf.shift _).meas.aestronglyMeasurable]
    simp only [drop_add]
  simp only [agree, i]
  rw [← gau_drop h hs.1, integral_map drop_cont.measurable.aemeasurable (hf.avg _).sq.meas.aestronglyMeasurable]

/-- Coordinate `j` is the first largest one. -/
def Lead {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : Prop := (∀ i, x i ≤ x j) ∧ ∀ i < j, x i < x j

theorem lead_meas {n : ℕ} (j : Fin n) : MeasurableSet {x : Fin n → ℝ | Lead x j} := by
  unfold Lead
  simp only [ofPred_and, ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))

theorem drop_score (h : Simplex r e) (x : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    ⟪e j, drop e (toLp 2 x)⟫ = √((r:ℝ) / (r + 1)) * ((r + 1 : ℝ) / r) * x j - √((r:ℝ) / (r + 1)) * (1 / r) * ∑ i, x i := by
  rw [drop, inner_smul_right, inner_sum]
  simp only [inner_smul_right, h.gram]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem drop_first (h : Simplex r e) (x : Fin (r + 1) → ℝ) (j : Fin (r + 1)) : First e j (drop e (toLp 2 x)) ↔ Lead x j := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have c : 0 < √((r:ℝ) / (r + 1)) * ((r + 1 : ℝ) / r) := by positivity
  simp only [First, Lead, drop_score h, sub_le_sub_iff_right, sub_lt_sub_iff_right, mul_le_mul_iff_right₀ c, mul_lt_mul_iff_right₀ c]

/-- The indicator that coordinate `j` leads. -/
def ahead {n : ℕ} (j : Fin n) (x : Fin n → ℝ) : ℝ := {x : Fin n → ℝ | Lead x j}.indicator (fun _ => 1) x

theorem ahead_slow {n : ℕ} (j : Fin n) : Slow 1 (ahead (n := n) j) where
  meas := measurable_const.indicator (lead_meas j)
  le x := by
    have a : |ahead j x| ≤ 1 := by
      unfold ahead
      by_cases hx : x ∈ {x : Fin n → ℝ | Lead x j}
      · rw [indicator_of_mem hx]; simp
      · rw [indicator_of_notMem hx]; simp
    linarith [len_nonneg x]

theorem ballot_drop (h : Simplex r e) (w : Ev r) (x : Fin (r + 1) → ℝ) : ballot e w (drop e (toLp 2 x)) = ∑ j, ⟪w, e j⟫ * ahead j x := by
  rw [ballot, win, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ahead
  by_cases hx : Lead x j
  · rw [indicator_of_mem (s := {x | First e j x}) ((drop_first h x j).mpr hx), indicator_of_mem (s := {x : Fin (r + 1) → ℝ | Lead x j}) hx, mul_one]
  · rw [indicator_of_notMem (s := {x | First e j x}) (fun k => hx ((drop_first h x j).mp k)), indicator_of_notMem (s := {x : Fin (r + 1) → ℝ | Lead x j}) hx, mul_zero, inner_zero_right]

/-- The moments of the event that coordinate `j` leads. -/
def portion {n : ℕ} (j : Fin n) (l : Fin n → ℕ) : ℝ := ∫ x, ahead j x * ∏ i, herm (l i) (x i) ∂gauss (Fin n)

theorem ahead_sum (h : Simplex r e) (x : Fin (r + 1) → ℝ) : ∑ j, ahead j x = 1 := by
  obtain ⟨j, hj⟩ := first_exists (e := e) (drop e (toLp 2 x))
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem (s := {x : Fin (r + 1) → ℝ | Lead x j}) ((drop_first h x j).mp hj) _
  · intro i _ hi
    exact indicator_of_notMem (s := {x : Fin (r + 1) → ℝ | Lead x i}) (fun k => hi (first_unique ((drop_first h x i).mpr k) hj)) _
  · exact fun k => absurd (Finset.mem_univ j) k

theorem herm_mean (n : ℕ) : ∫ x, herm (n + 1) x ∂gaussianReal 0 1 = 0 := by
  have := stein_line (F := fun _ => 1) (LipschitzWith.const 1) n
  simp only [deriv_const, zero_mul, integral_zero, one_mul] at this
  exact this.symm

theorem portion_total (h : Simplex r e) (I : Fin (m + 1) → Fin (r + 1)) : ∑ j, portion j (freq I) = 0 := by
  simp only [portion]
  rw [← integral_finsetSum _ fun j _ => word_slow (freq I) (ahead_slow j)]
  simp only [← Finset.sum_mul, ahead_sum h, one_mul]
  have a := integral_fintype_prod_eq_prod (μ := fun _ : Fin (r + 1) => gaussianReal 0 1) (𝕜 := ℝ) fun i x => herm (freq I i) x
  rw [gauss, a]
  refine Finset.prod_eq_zero (Finset.mem_univ (I 0)) ?_
  have p : 0 < freq I (I 0) := by rw [freq, Finset.card_pos]; exact ⟨0, by simp⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [hn]; exact herm_mean n

theorem drop_within (h : Simplex r e) (w : Ev r) : Within ‖w‖ fun x : Ev (r + 1) => ballot e w (drop e x) :=
  ⟨(ballot_meas w).comp drop_cont.measurable, fun _ => ballot_le h w _⟩

theorem moment_drop (h : Simplex r e) (w : Ev r) (I : Fin m → Fin (r + 1)) :
    (moment (fun x : Fin (r + 1) → ℝ => ballot e w (drop e (toLp 2 x))) I).re = ∑ j, ⟪w, e j⟫ * portion j (freq I) := by
  rw [moment_herm (mild_flat (drop_within h w).mild)]
  simp only [ballot_drop h, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun j _ => (word_slow (freq I) (ahead_slow j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **The coefficients of the gradient** in independent coordinates. -/
theorem clues_portion (h : Simplex r e) (m : ℕ) : clues e (m + 1) = (r + 1 : ℝ) / r * (((m + 1).factorial : ℝ)⁻¹ * ∑ I : Fin (m + 1) → Fin (r + 1), ∑ j, portion j (freq I) ^ 2) := by
  have a : clues e (m + 1) = ∑ i, bow (fun x : Ev (r + 1) => ballot e (axis i) (drop e x)) (m + 1) := by
    refine ser_unique (m + 1) (a := clues e) (b := fun n => ∑ i, bow (fun x : Ev (r + 1) => ballot e (axis i) (drop e x)) n) clues_nonneg (fun n => Finset.sum_nonneg fun _ _ => bow_nonneg _ _) (clues_total h)
      (summable_sum fun i _ => bow_total (drop_within h (axis i))) fun s hs => ?_
    rw [← clue_ser h ⟨hs.1.le, hs.2⟩, clue_agree h]
    have b := hasSum_sum fun i (_ : i ∈ Finset.univ) => bow_sum (drop_within h (axis i)).mild ⟨hs.1.le, hs.2⟩
    rw [Finset.sum_congr rfl fun i _ => (agree_drop h (ballot_within h (axis i)) ⟨hs.1.le, hs.2.le⟩).symm, ← b.tsum_eq, ser]
    exact tsum_congr fun n => by rw [Finset.sum_mul]
  rw [a]
  simp only [bow, coef, moment_drop h]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm, Finset.mul_sum (a := (r + 1 : ℝ) / r)]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  have b (i : Fin r) : ∑ j, ⟪axis i, e j⟫ * portion j (freq I) = (∑ j, portion j (freq I) • e j) i := by
    simp [axis, EuclideanSpace.inner_single_left, mul_comm]
  simp only [b]
  rw [← EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, h.gram, RCLike.conj_to_real]
  have t := portion_total h I
  have c (i : Fin (r + 1)) : ∑ j, portion i (freq I) * (portion j (freq I) * ((r + 1 : ℝ) / r * (if i = j then 1 else 0) - 1 / r)) = (r + 1 : ℝ) / r * portion i (freq I) ^ 2 := by
    have d : ∑ j, portion i (freq I) * (portion j (freq I) * ((r + 1 : ℝ) / r * (if i = j then 1 else 0) - 1 / r)) = (∑ j, (r + 1 : ℝ) / r * (portion i (freq I) * portion j (freq I)) * (if i = j then 1 else 0)) - portion i (freq I) * (1 / r) * ∑ j, portion j (freq I) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [d, t]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (c i)
  exact Finset.sum_congr rfl fun j _ => by ring
end GaussianCenters
#print axioms GaussianCenters.clues_portion
