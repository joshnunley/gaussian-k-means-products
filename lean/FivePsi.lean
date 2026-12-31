import FiveTour
/-! **The centered distribution function** as a power series times the density, and its even powers. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- The products `1·3·5⋯(2l-1)`. -/
def odds : ℕ → ℕ
  | 0 => 1
  | l + 1 => (2 * l + 1) * odds l

theorem odds_pos : ∀ l, 0 < odds l
  | 0 => one_pos
  | l + 1 => Nat.mul_pos (by omega) (odds_pos l)

theorem odds_fact : ∀ l, 2 ^ l * l.factorial ≤ odds (l + 1)
  | 0 => by simp [odds]
  | l + 1 => by
    have := odds_fact l
    rw [odds, pow_succ, Nat.factorial_succ]
    calc 2 ^ l * 2 * ((l + 1) * l.factorial) = (2 * (l + 1)) * (2 ^ l * l.factorial) := by ring
      _ ≤ (2 * (l + 1) + 1) * odds (l + 1) := Nat.mul_le_mul (by omega) this

theorem fact_odds (l : ℕ) : l.factorial ≤ odds l := by
  cases l with
  | zero => simp [odds]
  | succ l =>
    refine le_trans ?_ (odds_fact l)
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_pow_self one_lt_two))

theorem bell_neg (x : ℝ) : bell (-x) = bell x := by rw [bell_eq, bell_eq, neg_sq]

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have a : ∫ y, bell y = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have b := integral_comp_neg_Iic (-x) bell
  simp only [bell_neg, neg_neg] at b
  have c := integral_add_compl (measurableSet_Iic (a := x)) bell_int
  rw [compl_Iic, a] at c
  rw [cdf, b, cdf]; linarith

/-- The centered distribution function. -/
def psi (x : ℝ) : ℝ := cdf x - 1 / 2

theorem psi_neg (x : ℝ) : psi (-x) = -psi x := by rw [psi, cdf_neg, psi]; ring
theorem psi_zero : psi 0 = 0 := by have := psi_neg 0; rw [neg_zero] at this; linarith
theorem psi_deriv (x : ℝ) : HasDerivAt psi (bell x) x := (cdf_deriv x).sub_const _
theorem psi_cont : Continuous psi := cdf_cont.sub continuous_const
theorem psi_abs (x : ℝ) : |psi x| ≤ 1 / 2 := by rw [psi, abs_le]; constructor <;> linarith [cdf_nonneg x, cdf_le x]

/-- The partial sums. -/
def lead_part (N : ℕ) (x : ℝ) : ℝ := bell x * ∑ l ∈ Finset.range N, x ^ (2 * l + 1) / odds (l + 1)

theorem part_deriv (N : ℕ) (x : ℝ) : HasDerivAt (lead_part N) (bell x * (1 - x ^ (2 * N) / odds N)) x := by
  induction N with
  | zero =>
    have : lead_part 0 = fun _ => 0 := funext fun x => by simp [lead_part]
    rw [this]; simpa [odds] using hasDerivAt_const x (0:ℝ)
  | succ N ih =>
    have e : lead_part (N + 1) = fun x => lead_part N x + bell x * (x ^ (2 * N + 1) / odds (N + 1)) := funext fun x => by
      simp only [lead_part]; rw [Finset.sum_range_succ, mul_add]
    rw [e]
    have a := ih.add ((bell_deriv x).fun_mul ((hasDerivAt_pow (2 * N + 1) x).div_const (odds (N + 1) : ℝ)))
    refine a.congr_deriv ?_
    have o : (odds N : ℝ) ≠ 0 := by exact_mod_cast (odds_pos N).ne'
    have t : (2 * (N:ℝ) + 1) ≠ 0 := by positivity
    have q : (odds (N + 1) : ℝ) = (2 * N + 1) * odds N := by rw [odds]; push_cast; ring
    rw [q, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, pow_succ x (2 * N + 1), pow_succ x (2 * N)]
    push_cast
    field_simp; ring

theorem psi_rest (N : ℕ) (x : ℝ) : |psi x - lead_part N x| ≤ |x| ^ (2 * N) / odds N * |x| := by
  have o : (0:ℝ) < odds N := by exact_mod_cast odds_pos N
  have d (t : ℝ) : HasDerivAt (fun x => psi x - lead_part N x) (bell t * (t ^ (2 * N) / odds N)) t := ((psi_deriv t).sub (part_deriv N t)).congr_deriv (by ring)
  have c : Continuous fun t => bell t * (t ^ (2 * N) / odds N) := by have := bell_cont; fun_prop
  have i := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (c.intervalIntegrable 0 x)
  have z : psi 0 - lead_part N 0 = 0 := by rw [psi_zero]; simp [lead_part]
  rw [z, sub_zero] at i
  rw [← i, ← Real.norm_eq_abs]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (f := fun t => bell t * (t ^ (2 * N) / odds N)) (C := |x| ^ (2 * N) / odds N) fun t ht => by
    have tx : |t| ≤ |x| := by
      rcases le_total 0 x with h | h
      · rw [uIoc_of_le h] at ht; rw [abs_of_pos ht.1, abs_of_nonneg h]; exact ht.2
      · rw [uIoc_of_ge h] at ht; rw [abs_of_nonpos ht.2, abs_of_nonpos h]; linarith [ht.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bell_pos t), abs_div, abs_pow, abs_of_pos o]
    refine (mul_le_of_le_one_left (by positivity) (bell_le t)).trans ?_
    gcongr
  simpa using b

/-- The even factor of the series. -/
def even_ser (y : ℝ) : ℝ := ∑' l : ℕ, (1 / (odds (l + 1) : ℝ)) * y ^ l

theorem coef_le (l : ℕ) : 1 / (odds (l + 1) : ℝ) ≤ (1 / 2) ^ l / l.factorial := by
  have o : (0:ℝ) < odds (l + 1) := by exact_mod_cast odds_pos _
  have a : (2:ℝ) ^ l * l.factorial ≤ odds (l + 1) := by exact_mod_cast odds_fact l
  have f : (0:ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  rw [div_le_div_iff₀ o f, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem even_summable (y : ℝ) : Summable fun l : ℕ => (1 / (odds (l + 1) : ℝ)) * y ^ l := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (|y| / 2)) fun l => ?_
  have o : (0:ℝ) < odds (l + 1) := by exact_mod_cast odds_pos _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr o), abs_pow]
  calc 1 / (odds (l + 1) : ℝ) * |y| ^ l ≤ (1 / 2) ^ l / l.factorial * |y| ^ l := mul_le_mul_of_nonneg_right (coef_le l) (by positivity)
    _ = (|y| / 2) ^ l / l.factorial := by rw [div_pow, div_pow, one_pow]; ring

/-- **The series of the centered distribution function.** -/
theorem psi_eq (x : ℝ) : psi x = bell x * (x * even_ser (x ^ 2)) := by
  have a := (even_summable (x ^ 2)).hasSum.tendsto_sum_nat
  have b : Tendsto (fun N => lead_part N x) atTop (𝓝 (bell x * (x * even_ser (x ^ 2)))) := by
    refine ((a.const_mul x).const_mul (bell x)).congr fun N => ?_
    rw [lead_part, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [← pow_mul]; ring
  have c : Tendsto (fun N => |x| ^ (2 * N) / odds N * |x|) atTop (𝓝 0) := by
    have t := (FloorSemiring.tendsto_pow_div_factorial_atTop (|x| ^ 2)).mul_const |x|
    rw [zero_mul] at t
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) t
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
    rw [← pow_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast N.factorial_pos) (by exact_mod_cast fact_odds N)
  have d : Tendsto (fun N => psi x - lead_part N x) atTop (𝓝 0) := squeeze_zero_norm (fun N => psi_rest N x) c
  have e : Tendsto (fun N => psi x - lead_part N x) atTop (𝓝 (psi x - bell x * (x * even_ser (x ^ 2)))) := tendsto_const_nhds.sub b
  linarith [tendsto_nhds_unique d e]

/-- The coefficients of the powers of the even factor. -/
def pw : ℕ → ℕ → ℚ
  | 0, m => if m = 0 then 1 else 0
  | j + 1, m => ∑ i ∈ Finset.range (m + 1), pw j i * (1 / (odds (m - i + 1) : ℚ))

theorem pw_nonneg : ∀ j m, 0 ≤ pw j m
  | 0, m => by rw [pw]; split_ifs <;> norm_num
  | j + 1, m => by rw [pw]; exact Finset.sum_nonneg fun i _ => mul_nonneg (pw_nonneg j i) (by positivity)

theorem pw_le : ∀ j m, (pw j m : ℝ) ≤ ((j:ℝ) / 2) ^ m / m.factorial
  | 0, m => by
    rw [pw]
    by_cases h : m = 0
    · subst h; simp
    · simp [h]
  | j + 1, m => by
    rw [pw]
    push_cast
    have s : ∑ i ∈ Finset.range (m + 1), (pw j i : ℝ) * (1 / (odds (m - i + 1) : ℝ)) ≤ ∑ i ∈ Finset.range (m + 1), ((j:ℝ) / 2) ^ i / i.factorial * ((1 / 2) ^ (m - i) / (m - i).factorial) :=
      Finset.sum_le_sum fun i _ => mul_le_mul (pw_le j i) (coef_le _) (by positivity) (by positivity)
    refine s.trans (le_of_eq ?_)
    rw [show ((j:ℝ) + 1) / 2 = (j:ℝ) / 2 + 1 / 2 by ring, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    have im : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have c : (m.choose i : ℝ) = m.factorial / (i.factorial * (m - i).factorial) := Nat.cast_choose ℝ im
    rw [c]
    have f1 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    field_simp

theorem pw_sum (y : ℝ) : ∀ j, HasSum (fun m => (pw j m : ℝ) * y ^ m) (even_ser y ^ j) ∧ Summable fun m => ‖(pw j m : ℝ) * y ^ m‖
  | 0 => by
    have : (fun m => (pw 0 m : ℝ) * y ^ m) = fun m => if m = 0 then 1 else 0 := funext fun m => by
      rw [pw]; by_cases h : m = 0 <;> simp [h]
    constructor
    · rw [this, pow_zero]; exact hasSum_ite_eq 0 1
    · rw [funext fun m => congrArg norm (congrFun this m)]
      exact (hasSum_single 0 fun m hm => by simp [hm]).summable
  | j + 1 => by
    obtain ⟨h, n⟩ := pw_sum y j
    have n' : Summable fun l : ℕ => ‖(1 / (odds (l + 1) : ℝ)) * y ^ l‖ := (even_summable y).norm
    have e : (fun m => (pw (j + 1) m : ℝ) * y ^ m) = fun m => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, (pw j kl.1 : ℝ) * y ^ kl.1 * (1 / (odds (kl.2 + 1) : ℝ) * y ^ kl.2) := funext fun m => by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b => (pw j a : ℝ) * y ^ a * (1 / (odds (b + 1) : ℝ) * y ^ b)), pw]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have im : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have ym : y ^ m = y ^ i * y ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' im]
      rw [ym]; ring
    have s := summable_norm_sum_mul_antidiagonal_of_summable_norm n n'
    constructor
    · rw [e, pow_succ, ← h.tsum_eq, even_ser, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n n']
      exact s.of_norm.hasSum
    · rw [funext fun m => congrArg norm (congrFun e m)]; exact s
end GaussianCenters
#print axioms GaussianCenters.pw_sum
#print axioms GaussianCenters.psi_eq
