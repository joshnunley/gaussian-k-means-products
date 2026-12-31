import Mathlib
/-! **Power series with nonnegative coefficients** on the unit interval, with two derivatives. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GaussianCenters
variable {a : ℕ → ℝ} {s : ℝ}

/-- The sum of a power series. -/
def ser (a : ℕ → ℝ) (s : ℝ) : ℝ := ∑' i, a i * s ^ i
/-- The coefficients of the derivative. -/
def up (a : ℕ → ℝ) (i : ℕ) : ℝ := (i + 1) * a (i + 1)
/-- Coefficients which grow at most like a power. -/
def Grow (a : ℕ → ℝ) : Prop := ∃ M : ℝ, ∃ k : ℕ, 0 ≤ M ∧ ∀ i, |a i| ≤ M * ((i:ℝ) + 1) ^ k

theorem Grow.up (h : Grow a) : Grow (up a) := by
  obtain ⟨M, k, hM, h⟩ := h
  refine ⟨M * 2 ^ k, k + 1, by positivity, fun i => ?_⟩
  have := h (i + 1)
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  rw [GaussianCenters.up, abs_mul, abs_of_pos (by positivity)]
  push_cast at this
  calc ((i:ℝ) + 1) * |a (i + 1)| ≤ (i + 1) * (M * (2 * (i + 1)) ^ k) := by
        refine mul_le_mul_of_nonneg_left (this.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k) hM
    _ = _ := by rw [mul_pow]; ring

theorem Grow.of_summable (h : Summable a) : Grow a := by
  have h' := h.abs
  refine ⟨∑' i, |a i|, 0, tsum_nonneg fun _ => abs_nonneg _, fun i => ?_⟩
  rw [pow_zero, mul_one]
  exact h'.le_tsum i fun _ _ => abs_nonneg _

theorem Grow.bound (h : Grow a) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Summable fun i => |a i| * ρ ^ i := by
  obtain ⟨M, k, hM, h⟩ := h
  have s1 : Summable fun i : ℕ => M * 2 ^ k * (((i:ℝ) ^ k + 1) * ρ ^ i) := by
    have a1 := summable_pow_mul_geometric_of_norm_lt_one k (show ‖ρ‖ < 1 by rwa [Real.norm_of_nonneg h0])
    have a2 := summable_geometric_of_lt_one h0 h1
    refine ((a1.add a2).congr fun i => ?_).mul_left _
    ring
  refine s1.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have p : ((i:ℝ) + 1) ^ k ≤ 2 ^ k * ((i:ℝ) ^ k + 1) := by
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    rcases le_total (i:ℝ) 1 with q | q
    · calc ((i:ℝ) + 1) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (by have := pow_nonneg i0 k; linarith)
    · calc ((i:ℝ) + 1) ^ k ≤ (2 * i) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = 2 ^ k * (i:ℝ) ^ k := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc |a i| * ρ ^ i ≤ M * ((i:ℝ) + 1) ^ k * ρ ^ i := mul_le_mul_of_nonneg_right (h i) (by positivity)
    _ ≤ M * (2 ^ k * ((i:ℝ) ^ k + 1)) * ρ ^ i := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p hM) (by positivity)
    _ = _ := by ring

theorem Grow.summable (h : Grow a) (hs : |s| < 1) : Summable fun i => a i * s ^ i :=
  Summable.of_norm ((h.bound (abs_nonneg s) hs).congr fun i => by rw [Real.norm_eq_abs, abs_mul, abs_pow])

/-- The derivative of a power series. -/
theorem ser_deriv (h : Grow a) (hs : |s| < 1) : HasDerivAt (ser a) (ser (up a) s) s := by
  obtain ⟨ρ, h1, h2⟩ := exists_between hs
  have h0 : 0 ≤ ρ := (abs_nonneg s).trans h1.le
  have b := h.up.bound h0 h2
  have u : Summable fun i : ℕ => |(i:ℝ) * a i| * ρ ^ (i - 1) := by
    rw [← summable_nat_add_iff 1]
    refine b.congr fun i => ?_
    rw [up, Nat.add_sub_cancel]; push_cast; rfl
  have d := hasDerivAt_tsum_of_isPreconnected (g := fun (i : ℕ) y => a i * y ^ i) (g' := fun i y => a i * ((i:ℝ) * y ^ (i - 1))) (t := Metric.ball 0 ρ) (y₀ := s) (y := s) u Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
    (fun i y _ => (hasDerivAt_pow i y).const_mul _) (fun i y hy => ?_) (by simpa using h1) (h.summable hs) (by simpa using h1)
  · have z : Summable fun i : ℕ => a i * ((i:ℝ) * s ^ (i - 1)) := by
      refine Summable.of_norm_bounded u fun i => ?_
      rw [Real.norm_eq_abs, show a i * ((i:ℝ) * s ^ (i - 1)) = i * a i * s ^ (i - 1) by ring, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) h1.le _) (abs_nonneg _)
    have e : ∑' i : ℕ, a i * ((i:ℝ) * s ^ (i - 1)) = ser (up a) s := by
      rw [z.tsum_eq_zero_add, ser]
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
      exact tsum_congr fun i => by rw [up]; push_cast; ring
    rw [e] at d; exact d
  · rw [Real.norm_eq_abs, show a i * ((i:ℝ) * y ^ (i - 1)) = i * a i * y ^ (i - 1) by ring, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) ?_ _) (abs_nonneg _)
    have : ‖y - 0‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    rw [sub_zero] at this; exact this.le

theorem ser_zero (a : ℕ → ℝ) : ser a 0 = a 0 := by
  rw [ser, tsum_eq_single 0 fun i hi => by simp [hi]]; simp

theorem ser_nonneg (h : ∀ i, 0 ≤ a i) (h0 : 0 ≤ s) : 0 ≤ ser a s := tsum_nonneg fun i => mul_nonneg (h i) (pow_nonneg h0 i)

theorem ser_mono (h : ∀ i, 0 ≤ a i) (g : Grow a) {t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t < 1) : ser a s ≤ ser a t := by
  have ht : |t| < 1 := by rwa [abs_of_nonneg (h0.trans hst)]
  have hs : |s| < 1 := by rw [abs_of_nonneg h0]; exact hst.trans_lt h1
  exact (g.summable hs).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hst i) (h i)) (g.summable ht)

theorem ser_cont (h : ∀ i, 0 ≤ a i) (hs : Summable a) : ContinuousOn (ser a) (Icc 0 1) :=
  continuousOn_tsum (fun i => (continuous_const.mul (continuous_pow i)).continuousOn) hs fun i x hx => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h i), abs_pow, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (h i) (pow_le_one₀ hx.1 hx.2)

theorem up_nonneg (h : ∀ i, 0 ≤ a i) (i : ℕ) : 0 ≤ up a i := mul_nonneg (by positivity) (h _)

/-- The derivative is integrable up to the endpoint. -/
theorem ser_int (h : ∀ i, 0 ≤ a i) (hs : Summable a) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) :
    IntervalIntegrable (ser (up a)) volume u v ∧ ∫ x in u..v, ser (up a) x = ser a v - ser a u := by
  have c : ContinuousOn (ser a) (Icc u v) := (ser_cont h hs).mono (Icc_subset_Icc h0 h1)
  have g := Grow.of_summable hs
  have d (x) (hx : x ∈ Ioo u v) : HasDerivAt (ser a) (ser (up a) x) x := ser_deriv g (by rw [abs_of_pos (h0.trans_lt hx.1)]; exact hx.2.trans_le h1)
  have i : IntervalIntegrable (ser (up a)) volume u v := by
    refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := ser a) (by rwa [uIcc_of_le huv]) (fun x hx => ?_) fun x hx => ?_
    · rw [min_eq_left huv, max_eq_right huv] at hx; exact d x hx
    · rw [min_eq_left huv, max_eq_right huv] at hx; exact ser_nonneg (up_nonneg h) (h0.trans hx.1.le)
  exact ⟨i, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv c d i⟩

/-- A curve: a centered power series with a finite slope at one and no slope at zero. -/
structure Curve (c : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  zero : c 0 = 0
  one : c 1 = 0
  slope : Summable (up c)

namespace Curve
variable {c : ℕ → ℝ} (h : Curve c)
include h

theorem summable : Summable c := by
  rw [← summable_nat_add_iff 1]
  refine h.slope.of_nonneg_of_le (fun i => h.nonneg _) fun i => ?_
  have : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have := h.nonneg (i + 1)
  rw [up]; nlinarith

theorem slope_zero : ser (up c) 0 = 0 := by rw [ser_zero, up, zero_add, h.one, mul_zero]

theorem bend_nonneg {s : ℝ} (h0 : 0 ≤ s) : 0 ≤ ser (up (up c)) s := ser_nonneg (up_nonneg (up_nonneg h.nonneg)) h0

theorem bend_int : IntervalIntegrable (ser (up (up c))) volume 0 1 := (ser_int (up_nonneg h.nonneg) h.slope le_rfl zero_le_one le_rfl).1

/-- **The value above a point as an integral of the second derivative.** -/
theorem above {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ∫ u in (0:ℝ)..1, ser (up (up c)) u * (1 - max u y) = ser c 1 - ser c y := by
  have n1 := up_nonneg h.nonneg
  have j1 := ser_int n1 h.slope le_rfl h0 h1
  have j2 := ser_int n1 h.slope h0 h1 le_rfl
  have k2 := ser_int h.nonneg h.summable h0 h1 le_rfl
  have e1 : ∫ u in (0:ℝ)..y, ser (up (up c)) u * (1 - max u y) = ser (up c) y * (1 - y) := by
    rw [intervalIntegral.integral_congr (g := fun u => ser (up (up c)) u * (1 - y)) fun u hu => by
      rw [uIcc_of_le h0] at hu; simp only [max_eq_right hu.2], intervalIntegral.integral_mul_const, j1.2, h.slope_zero, sub_zero]
  have cs := (ser_cont n1 h.slope).mono (Icc_subset_Icc_left h0)
  have i2 : IntervalIntegrable (fun u => ser (up (up c)) u * (1 - u)) volume y 1 := j2.1.mul_continuousOn (by fun_prop)
  have e2 : ∫ u in y..1, ser (up (up c)) u * (1 - max u y) = ser c 1 - ser c y - ser (up c) y * (1 - y) := by
    rw [intervalIntegral.integral_congr (g := fun u => ser (up (up c)) u * (1 - u)) fun u hu => by
      rw [uIcc_of_le h1] at hu; simp only [max_eq_left hu.1]]
    have d := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 (f := fun u => ser (up c) u * (1 - u)) (f' := fun u => ser (up (up c)) u * (1 - u) + ser (up c) u * (-1)) (cs.mul (by fun_prop)) (fun u hu => by
      have := (ser_deriv (Grow.of_summable h.slope) (show |u| < 1 by rw [abs_of_pos (h0.trans_lt hu.1)]; exact hu.2)).mul ((hasDerivAt_id u).const_sub 1)
      exact this) (i2.add (k2.1.mul_const _))
    rw [intervalIntegral.integral_add i2 (k2.1.mul_const _), intervalIntegral.integral_mul_const, k2.2] at d
    simp only [sub_self, mul_zero] at d
    linarith
  have m : ContinuousOn (fun u => 1 - max u y) (uIcc 0 1) := by fun_prop
  have i := h.bend_int.mul_continuousOn m
  have p1 := i.mono_set (show uIcc 0 y ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le h0]; exact Icc_subset_Icc_right h1)
  have p2 := i.mono_set (show uIcc y 1 ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le h1]; exact Icc_subset_Icc_left h0)
  rw [← intervalIntegral.integral_add_adjacent_intervals p1 p2, e1, e2]
  ring
end Curve
end GaussianCenters
#print axioms GaussianCenters.Curve.above
