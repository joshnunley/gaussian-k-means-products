import FiveTangent
/-! **Five to eight centers**: the optimal profile starts below `1/√h₀` when a family of polynomial inequalities holds. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {c : ℕ → ℝ} {P : ℝ → ℝ}

/-- The normalized coefficients of the first derivative. -/
def part (c : ℕ → ℝ) (j : ℕ) : ℝ := up c (j + 1) / up (up c) 0

/-- The polynomial inequalities that exclude a first contact. -/
def Room (c : ℕ → ℝ) : Prop := ∀ q ∈ Ioc (0:ℝ) 1, ∀ x, 1 ≤ x * (1 - lean3 c * q) → x * up (up c) 0 ≤ 1 → (∀ n, ∑ j ∈ Finset.range n, part c j * q ^ j ≤ x) → ∃ l : ℕ, ∑ j ∈ Finset.range l, ((l:ℝ) - j) * part c j * q ^ j + x ^ 2 < (l + 1) * x

theorem Grow.shift {a : ℕ → ℝ} (h : Grow a) (n : ℕ) : Grow fun j => a (j + n) := by
  obtain ⟨M, k, M0, b⟩ := h
  refine ⟨M * ((n:ℝ) + 1) ^ k, k, by positivity, fun i => (b (i + n)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) M0
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (Nat.cast_nonneg i : (0:ℝ) ≤ i)]

theorem ser_split {a : ℕ → ℝ} (h : Grow a) {s : ℝ} (hs : |s| < 1) (n : ℕ) : ser a s = ∑ i ∈ Finset.range n, a i * s ^ i + s ^ n * ser (fun j => a (j + n)) s := by
  rw [ser, ← (h.summable hs).sum_add_tsum_nat_add n, ser, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun j => by rw [pow_add]; ring

section
variable (h : Curve c) (h0 : 0 < up (up c) 0)
include h h0

theorem part_nonneg (j : ℕ) : 0 ≤ part c j := div_nonneg (up_nonneg h.nonneg _) h0.le
theorem part_sum : Summable (part c) := ((summable_nat_add_iff 1).mpr h.slope).div_const _
theorem up_part (j : ℕ) : up c (j + 1) = up (up c) 0 * part c j := by rw [part]; field_simp
theorem bend_part (j : ℕ) : up (up c) j = up (up c) 0 * ((j + 1) * part c j) := by
  rw [show up (up c) j = ((j:ℝ) + 1) * up c (j + 1) from rfl, up_part h h0]; ring

theorem slope_part {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ser (up c) s = up (up c) 0 * (s * ser (part c) s) := by
  have sm : Summable fun i => up c i * s ^ i := h.slope.of_nonneg_of_le (fun i => mul_nonneg (up_nonneg h.nonneg i) (pow_nonneg hs.1 i)) fun i =>
    mul_le_of_le_one_right (up_nonneg h.nonneg i) (pow_le_one₀ hs.1 hs.2)
  rw [ser, sm.tsum_eq_zero_add, ser, ← tsum_mul_left, ← tsum_mul_left]
  have : up c 0 = 0 := by rw [up, zero_add, h.one, mul_zero]
  rw [this, zero_mul, zero_add]
  exact tsum_congr fun j => by rw [up_part h h0, pow_succ]; ring

theorem lean_part : lean3 c = part c 1 := by
  rw [lean3, bend_part h h0 1]; push_cast; field_simp; ring

/-- The second derivative against the truncated first derivative. -/
theorem bend_trunc {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (l : ℕ) : up (up c) 0 * ((l + 1) * ser (part c) s) ≤ ser (up (up c)) s + up (up c) 0 * ∑ j ∈ Finset.range l, ((l:ℝ) - j) * part c j * s ^ j := by
  have a1 : |s| < 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  have gp : Grow (part c) := Grow.of_summable (part_sum h h0)
  rw [ser_split gp a1 l, ser_split h.bend_grow a1 l, mul_add ((l:ℝ) + 1), Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [bend_part h h0 j]; ring)) ?_
  have t : (l + 1 : ℝ) * ser (fun j => part c (j + l)) s * up (up c) 0 ≤ ser (fun j => up (up c) (j + l)) s := by
    rw [ser, ser, ← tsum_mul_left, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun j => ?_) ((((gp.shift l).summable a1).mul_left _).mul_right _) ((h.bend_grow.shift l).summable a1)
    rw [bend_part h h0 (j + l)]
    have := mul_nonneg (mul_nonneg h0.le (part_nonneg h h0 (j + l))) (pow_nonneg hs.1 j)
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    nlinarith [mul_nonneg j0 this]
  have := mul_le_mul_of_nonneg_left t (pow_nonneg hs.1 l)
  linarith
end

namespace Optimal
variable (h : Curve c) (hP : Optimal c P)
include h hP

/-- A shift of the end point of the double integral. -/
theorem two_shift {t q : ℝ} (t0 : 0 ≤ t) (tq : t ≤ q) (q1 : q ≤ 1) : two c P t = two c P q - (q - t) * one c P q + ∫ s in t..q, force c P s * (s - t) := by
  have i := hP.force_sub h le_rfl (t0.trans tq) q1
  have i1 := hP.force_sub h le_rfl t0 (tq.trans q1)
  have i2 := hP.force_sub h t0 tq q1
  have j1 : IntervalIntegrable (fun s => force c P s * (t - s)) volume 0 t := i1.mul_continuousOn (by fun_prop)
  have j2 : IntervalIntegrable (fun s => force c P s * (t - s)) volume t q := i2.mul_continuousOn (by fun_prop)
  have j3 : IntervalIntegrable (fun s => force c P s * (q - s)) volume 0 q := i.mul_continuousOn (by fun_prop)
  have a := intervalIntegral.integral_add_adjacent_intervals j1 j2
  have b : ∫ s in (0:ℝ)..q, force c P s * (t - s) = two c P q - (q - t) * one c P q := by
    rw [two, one, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub j3 (i.const_mul _)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  have d : ∫ s in t..q, force c P s * (s - t) = -∫ s in t..q, force c P s * (t - s) := by
    rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ => by ring
  rw [d, ← b, ← a, two]; ring

theorem two_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt (two c P) (one c P q) q := by
  have co : ContinuousOn (force c P) (Ioo 0 1) := fun s hs => (hP.force_cont h hs).continuousWithinAt
  have i := hP.force_sub h le_rfl hq.1.le hq.2.le
  have j : IntervalIntegrable (fun s => force c P s * s) volume 0 q := i.mul_continuousOn (by fun_prop)
  have d1 := intervalIntegral.integral_hasDerivAt_right i (co.stronglyMeasurableAtFilter isOpen_Ioo q hq) (hP.force_cont h hq)
  have d2 := intervalIntegral.integral_hasDerivAt_right j ((co.mul continuousOn_id).stronglyMeasurableAtFilter isOpen_Ioo q hq) ((hP.force_cont h hq).mul continuousAt_id)
  have d := ((hasDerivAt_id q).mul d1).sub d2
  have e : two c P =ᶠ[𝓝 q] fun q => q * (∫ s in (0:ℝ)..q, force c P s) - ∫ s in (0:ℝ)..q, force c P s * s := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with u hu
    have i' := hP.force_sub h le_rfl hu.1.le hu.2.le
    have j' : IntervalIntegrable (fun s => force c P s * s) volume 0 u := i'.mul_continuousOn (by fun_prop)
    rw [two, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (i'.const_mul _) j']
    exact intervalIntegral.integral_congr fun s _ => by ring
  refine (HasDerivAt.congr_of_eventuallyEq ?_ e)
  refine d.congr_deriv ?_
  simp only [id, one]; ring

/-- The profile starts with an affine part. -/
theorem first_line (h0 : 0 < up (up c) 0) (h1 : 0 < up (up c) 1) (dip : part c 2 < lean3 c ^ 2) (big : 1 ≤ up (up c) 0 * P 0 ^ 2) :
    ∃ q ∈ Ioo (0:ℝ) 1, ∃ m, ∀ s ∈ Icc 0 q, P s = P 0 * (1 - m * s) := by
  obtain ⟨one, tan⟩ := hP.tangent h h0 h1 big
  have P0 : 0 < P 0 := hP.pos 0 ⟨le_rfl, one_pos⟩
  set α := lean3 c with hα
  have α0 : 0 < α := div_pos h1 (by positivity)
  have eα : up (up c) 1 = 2 * α * up (up c) 0 := by rw [hα, lean3]; field_simp
  have w0 : ser (fun j => up (up c) (j + 2)) 0 < 3 * α ^ 2 * up (up c) 0 := by
    rw [ser_zero, zero_add, bend_part h h0 2]; push_cast; nlinarith
  have cw := (ser_deriv (h.bend_grow.shift 2) (show |(0:ℝ)| < 1 by simp)).continuousAt
  have ev : ∀ᶠ s in 𝓝 (0:ℝ), ser (fun j => up (up c) (j + 2)) s < 3 * α ^ 2 * up (up c) 0 := cw.eventually_lt_const w0
  obtain ⟨δ, hδ, k⟩ := Metric.eventually_nhds_iff.mp ev
  set q := min (min (δ / 2) (1 / 2)) (1 / (2 * α)) with hq
  have q0 : 0 < q := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have q1 : q ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have qδ : q < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have qα : α * q ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right (min (δ / 2) (1 / 2)) (1 / (2 * α))) α0.le
    refine this.trans (le_of_eq ?_); field_simp
  have qq : q ∈ Ioo (0:ℝ) 1 := ⟨q0, by linarith⟩
  -- the force is negative on the interval
  have neg (s) (hs : s ∈ Ioo 0 q) : force c P s < 0 := by
    have s1 : s < 1 := hs.2.trans qq.2
    have a := k (show dist s 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans qδ)
    have sp := ser_split h.bend_grow (show |s| < 1 by rw [abs_of_pos hs.1]; exact s1) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one, eα] at sp
    have ps := hP.pos s ⟨hs.1.le, s1⟩
    have tn := tan s ⟨hs.1.le, s1.le⟩
    set y := α * s with hy
    have y0 : 0 < y := mul_pos α0 hs.1
    have y1 : y < 1 := by have := mul_lt_mul_of_pos_left hs.2 α0; linarith
    have b : up (up c) 0 * (1 + 2 * y + 3 * y ^ 2) ≤ (P s ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (mul_pos h0 (by positivity)) (by positivity)]
      have p2 : P s ^ 2 ≤ P 0 ^ 2 * (1 - y) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ps.le tn 2
      refine p2.trans ?_
      rw [mul_inv, ← eq_inv_of_mul_eq_one_right one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← one_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos (pow_pos y0 3) (show 0 < 4 - 3 * y by linarith)]
    have s2 := mul_lt_mul_of_pos_left a (pow_pos hs.1 2)
    rw [force, sp]
    have : up (up c) 0 * (1 + 2 * y + 3 * y ^ 2) = up (up c) 0 + 2 * α * up (up c) 0 * s + s ^ 2 * (3 * α ^ 2 * up (up c) 0) := by rw [hy]; ring
    linarith
  obtain ⟨κ, κ0, t⟩ := hP.toAdm.weak.support qq
  have v := hP.bent_vary h qq κ0 t
  have i : IntervalIntegrable (fun s => -(force c P s * (P q + κ * (q - s) - P s))) volume 0 q :=
    (((hP.force_sub h le_rfl q0.le qq.2.le).mul_continuousOn (by rw [uIcc_of_le q0.le]; exact ContinuousOn.sub (by fun_prop) (hP.cont.mono (Icc_subset_Icc_right qq.2.le)))).neg)
  have zero (s₀) (hs₀ : s₀ ∈ Ioo 0 q) : P s₀ = P q + κ * (q - s₀) := by
    refine le_antisymm (t s₀ ⟨hs₀.1.le, hs₀.2.le.trans qq.2.le⟩) ?_
    by_contra nz
    have nz := not_le.mp nz
    have m1 := i.mono_set (show uIcc 0 s₀ ⊆ uIcc 0 q by rw [uIcc_of_le q0.le, uIcc_of_le hs₀.1.le]; exact Icc_subset_Icc_right hs₀.2.le)
    have m2 := i.mono_set (show uIcc s₀ q ⊆ uIcc 0 q by rw [uIcc_of_le q0.le, uIcc_of_le hs₀.2.le]; exact Icc_subset_Icc_left hs₀.1.le)
    have p1 := intervalIntegral.intervalIntegral_pos_of_pos_on m1 (fun s hs => by
      have sq : s ∈ Ioo 0 q := ⟨hs.1, hs.2.trans hs₀.2⟩
      have tr := tri hP.conc (x := s) (y := s₀) (z := q) ⟨hs.1.le, sq.2.le.trans qq.2.le⟩ ⟨q0.le, qq.2.le⟩ hs.2.le hs₀.2.le
      have : 0 < P q + κ * (q - s) - P s := by
        have a : 0 < (P q + κ * (q - s₀) - P s₀) * (q - s) := mul_pos (by linarith) (by linarith [sq.2])
        have b : (P q + κ * (q - s₀) - P s₀) * (q - s) ≤ (P q + κ * (q - s) - P s) * (q - s₀) := by nlinarith
        exact (pos_iff_pos_of_mul_pos (a.trans_le b)).mpr (by linarith [hs₀.2])
      nlinarith [neg s sq]) hs₀.1
    have p2 := intervalIntegral.integral_nonneg_of_ae_restrict hs₀.2.le (μ := volume) (f := fun s => -(force c P s * (P q + κ * (q - s) - P s))) (by
      have : ∀ᵐ s ∂(volume.restrict (Icc s₀ q)), s ≠ q := ae_restrict_of_ae (Measure.ae_ne volume q)
      filter_upwards [this, ae_restrict_mem measurableSet_Icc] with s sn hs
      have sq : s ∈ Ioo 0 q := ⟨hs₀.1.trans_le hs.1, lt_of_le_of_ne hs.2 sn⟩
      have a := t s ⟨sq.1.le, sq.2.le.trans qq.2.le⟩
      have := neg s sq
      simp only [Pi.zero_apply]
      nlinarith)
    have e := intervalIntegral.integral_add_adjacent_intervals m1 m2
    rw [intervalIntegral.integral_neg (a := 0) (b := q)] at e
    linarith
  have at0 : P 0 = P q + κ * q := by
    refine le_antisymm (by have := t 0 ⟨le_rfl, zero_le_one⟩; rwa [sub_zero] at this) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set s := min (q / 2) (ε / (κ + 1)) with hs
    have s0 : 0 < s := lt_min (by positivity) (by positivity)
    have sq : s < q := (min_le_left _ _).trans_lt (by linarith)
    have a := hP.anti (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩) ⟨s0.le, (sq.trans qq.2).le⟩ s0.le
    rw [zero s ⟨s0, sq⟩] at a
    have b : (κ + 1) * s ≤ ε := by
      have := mul_le_mul_of_nonneg_left (min_le_right (q / 2) (ε / (κ + 1))) (show 0 ≤ κ + 1 by positivity)
      refine this.trans (le_of_eq ?_); field_simp
    nlinarith
  refine ⟨q, qq, κ / P 0, fun s hs => ?_⟩
  have e : P 0 * (1 - κ / P 0 * s) = P q + κ * (q - s) := by
    have : P 0 * (1 - κ / P 0 * s) = P 0 - κ * s := by field_simp
    rw [this, at0]; ring
  rw [e]
  rcases eq_or_lt_of_le hs.1 with a | a
  · rw [← a, at0]; ring
  · rcases eq_or_lt_of_le hs.2 with b | b
    · rw [b]; ring
    · exact zero s ⟨a, b⟩

/-- **Five to eight centers.** The optimal profile starts strictly below `1/√h₀`. -/
theorem low_of_room (h0 : 0 < up (up c) 0) (h1 : 0 < up (up c) 1) (K : ser (up c) 1 ≤ 1) (dip : part c 2 < lean3 c ^ 2) (room : Room c) : up (up c) 0 * P 0 ^ 2 < 1 := by
  by_contra big
  have big := not_lt.mp big
  obtain ⟨eq1, tan⟩ := hP.tangent h h0 h1 big
  obtain ⟨q₀, hq₀, m, line₀⟩ := hP.first_line h h0 h1 dip big
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have P0 : 0 < P 0 := hP.pos 0 ⟨le_rfl, one_pos⟩
  set α := lean3 c with hα
  have α0 : 0 < α := div_pos h1 (by positivity)
  have αm : α ≤ m := by
    have a := tan q₀ ⟨hq₀.1.le, hq₀.2.le⟩
    rw [line₀ q₀ ⟨hq₀.1.le, le_rfl⟩] at a
    have := le_of_mul_le_mul_left a P0
    exact le_of_mul_le_mul_right (by linarith) hq₀.1
  have m0 : 0 < m := α0.trans_le αm
  -- the profile lies below the line
  have under (s) (hs : s ∈ Icc (0:ℝ) 1) : P s ≤ P 0 * (1 - m * s) := by
    rcases le_total s q₀ with a | a
    · exact (line₀ s ⟨hs.1, a⟩).le
    · have t := tri hP.conc zero hs hq₀.1.le a
      rw [line₀ q₀ ⟨hq₀.1.le, le_rfl⟩, sub_zero, sub_zero] at t
      refine le_of_mul_le_mul_right ?_ hq₀.1
      nlinarith
  have fall : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → α * P 0 * (y - x) ≤ P x - P y := by
    intro x hx y hy xy
    rcases eq_or_lt_of_le hx.1 with e | x0
    · rw [← e]; have := tan y hy; nlinarith
    · have t := tri hP.conc zero hy hx.1 xy
      have a := mul_le_mul_of_nonneg_right (tan x hx) (sub_nonneg.mpr xy)
      refine le_of_mul_le_mul_right ?_ x0
      nlinarith
  have G (q) (hq : q ∈ Icc (0:ℝ) 1) : two c P q ≤ 0 := hP.two_nonpos h (mul_pos α0 P0) fall hq
  -- the end of the affine part
  set S := {s ∈ Icc (0:ℝ) 1 | P s - P 0 * (1 - m * s) = 0} with hS
  have clS : IsClosed S := by
    have k : ContinuousOn (fun s => P s - P 0 * (1 - m * s)) (Icc 0 1) := hP.cont.sub (by fun_prop)
    exact k.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
  have mS : q₀ ∈ S := ⟨⟨hq₀.1.le, hq₀.2.le⟩, by rw [line₀ q₀ ⟨hq₀.1.le, le_rfl⟩, sub_self]⟩
  have bdS : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  set q := sSup S with hq
  have uS : q ∈ S := clS.csSup_mem ⟨_, mS⟩ bdS
  have q0 : 0 < q := hq₀.1.trans_le (le_csSup bdS mS)
  have q1 : q ≤ 1 := uS.1.2
  have line (s) (hs : s ∈ Icc 0 q) : P s = P 0 * (1 - m * s) := by
    refine le_antisymm (under s ⟨hs.1, hs.2.trans q1⟩) ?_
    have t := tri hP.conc zero uS.1 hs.1 hs.2
    rw [sub_eq_zero.mp uS.2, sub_zero, sub_zero] at t
    refine le_of_mul_le_mul_right ?_ q0
    nlinarith
  have below (s) (hs : s ∈ Ioc q 1) : P s < P 0 * (1 - m * s) := lt_of_le_of_ne (under s ⟨q0.le.trans hs.1.le, hs.2⟩) fun e =>
    absurd (le_csSup bdS ⟨⟨q0.le.trans hs.1.le, hs.2⟩, sub_eq_zero.mpr e⟩) (not_le.mpr hs.1)
  -- the integral of the reciprocal square over the affine part
  have ray {t : ℝ} (t0 : 0 ≤ t) (tq : t ≤ q) (mt : m * t < 1) : ∫ s in (0:ℝ)..t, ((P s) ^ 2)⁻¹ = up (up c) 0 * (t / (1 - m * t)) := by
    rw [← (ray_integral h hP t0 mt m0.le).2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le t0] at hs
    rw [line s ⟨hs.1, hs.2.trans tq⟩, mul_pow, mul_inv, ← eq_inv_of_mul_eq_one_left eq1]
  have mt1 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (tq : t ≤ q) : m * t < 1 := by
    have := hP.pos t ⟨ht.1.le, ht.2⟩
    rw [line t ⟨ht.1.le, tq⟩] at this
    have := (pos_iff_pos_of_mul_pos this).mp P0; linarith
  have both : two c P q = 0 ∧ one c P q = 0 ∧ m * q < 1 := by
    rcases eq_or_lt_of_le q1 with e | l
    · -- the affine part is everything
      have mh : up (up c) 0 + m ≤ 1 := by
        have lim : Tendsto (fun t : ℝ => (up (up c) 0 + m) * t) (𝓝[<] 1) (𝓝 ((up (up c) 0 + m) * 1)) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
        have := le_of_tendsto lim (b := 1) (by
          filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
          have mt := mt1 ht (ht.2.le.trans e.ge)
          have a := hP.square_part h ht.1.le ht.2.le
          have a := a.trans K
          rw [ray ht.1.le (ht.2.le.trans e.ge) mt, mul_div_assoc', div_le_one (by linarith)] at a
          linarith)
        linarith
      have m1 : m < 1 := by linarith
      have P1 : P 1 = P 0 * (1 - m) := by have := line 1 ⟨zero_le_one, e.ge⟩; rwa [mul_one] at this
      have p1 : 0 < P 1 := by rw [P1]; exact mul_pos P0 (by linarith)
      have v1 := hP.vary h (b := fun s => P s + 1) ⟨hP.cont.add continuousOn_const, fun x hx y hy hxy => add_le_add (hP.anti hx hy hxy) le_rfl, hP.conc.add_const 1, fun s hs => add_nonneg (hP.nonneg s hs) zero_le_one⟩
      have v2 := hP.vary h (b := fun s => P s + (-P 1)) ⟨hP.cont.add continuousOn_const, fun x hx y hy hxy => add_le_add (hP.anti hx hy hxy) le_rfl, hP.conc.add_const _, fun s hs => by
        have := hP.anti hs ⟨zero_le_one, le_rfl⟩ hs.2; linarith⟩
      have v3 := hP.vary h (b := fun s => P s + (1 - s)) ⟨hP.cont.add (by fun_prop), fun x hx y hy hxy => add_le_add (hP.anti hx hy hxy) (by linarith), conc_of_tri (convex_Icc 0 1) fun x hx z hz y xy yz => by
        have := tri hP.conc hx hz xy.le yz.le; nlinarith, fun s hs => add_nonneg (hP.nonneg s hs) (by linarith [hs.2])⟩
      simp only [add_sub_cancel_left] at v1 v2 v3
      rw [intervalIntegral.integral_mul_const] at v1 v2
      have o : one c P 1 = 0 := by
        have a : 0 ≤ one c P 1 * 1 := v1
        have b : 0 ≤ one c P 1 * -P 1 := v2
        nlinarith
      have tw : two c P 1 = 0 := le_antisymm (G 1 ⟨zero_le_one, le_rfl⟩) v3
      rw [e, mul_one]; exact ⟨tw, o, m1⟩
    · have io : q ∈ Ioo (0:ℝ) 1 := ⟨q0, l⟩
      have g : two c P q = 0 := le_antisymm (G q ⟨q0.le, q1⟩) (hP.extend h io line below)
      have mx : IsLocalMax (two c P) q := by
        filter_upwards [isOpen_Ioo.mem_nhds io] with u hu
        rw [g]; exact G u ⟨hu.1.le, hu.2.le⟩
      exact ⟨g, mx.hasDerivAt_eq_zero (hP.two_deriv h io), mt1 io le_rfl⟩
  obtain ⟨g, o, mq⟩ := both
  -- the value of the first derivative at the end
  have A : ser (part c) q = (1 - m * q)⁻¹ := by
    have i := (ser_int (up_nonneg h.nonneg) h.slope le_rfl q0.le q1)
    have a : one c P q = ser (up c) q - up (up c) 0 * (q / (1 - m * q)) := by
      have sub : uIcc 0 q ⊆ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one, uIcc_of_le q0.le]; exact Icc_subset_Icc_right q1
      rw [one]; unfold force
      rw [intervalIntegral.integral_sub i.1 ((hP.square h).1.mono_set sub), i.2, h.slope_zero, sub_zero, ray q0.le le_rfl mq]
    rw [o, slope_part h h0 ⟨q0.le, q1⟩] at a
    have : up (up c) 0 * q * (ser (part c) q - (1 - m * q)⁻¹) = 0 := by rw [div_eq_mul_inv] at a; linarith
    rcases mul_eq_zero.mp this with b | b
    · exact absurd b (by positivity)
    · linarith
  have pq : 0 < 1 - m * q := by linarith
  have x1 : 1 ≤ ser (part c) q * (1 - α * q) := by
    rw [A, inv_mul_eq_div, le_div_iff₀ pq]
    have := mul_le_mul_of_nonneg_right αm q0.le; linarith
  have x2 : ser (part c) q * up (up c) 0 ≤ 1 := by
    have a := slope_part h h0 (s := 1) ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at a
    refine le_trans ?_ (a.symm.le.trans K)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    refine Summable.tsum_le_tsum (fun i => ?_) ?_ (by simpa using part_sum h h0)
    · rw [one_pow]; exact mul_le_mul_of_nonneg_left (pow_le_one₀ q0.le q1) (part_nonneg h h0 i)
    · exact (part_sum h h0).of_nonneg_of_le (fun i => mul_nonneg (part_nonneg h h0 i) (pow_nonneg q0.le i)) fun i => mul_le_of_le_one_right (part_nonneg h h0 i) (pow_le_one₀ q0.le q1)
  have x3 (n : ℕ) : ∑ j ∈ Finset.range n, part c j * q ^ j ≤ ser (part c) q :=
    ((part_sum h h0).of_nonneg_of_le (fun i => mul_nonneg (part_nonneg h h0 i) (pow_nonneg q0.le i)) fun i => mul_le_of_le_one_right (part_nonneg h h0 i) (pow_le_one₀ q0.le q1)).sum_le_tsum _
      fun i _ => mul_nonneg (part_nonneg h h0 i) (pow_nonneg q0.le i)
  obtain ⟨l, hl⟩ := room q ⟨q0, q1⟩ _ x1 x2 x3
  -- the inequality persists to the left
  set g' : ℝ → ℝ := fun s => ∑ j ∈ Finset.range l, ((l:ℝ) - j) * part c j * s ^ j + ((1 - m * s) ^ 2)⁻¹ - (l + 1) * ser (part c) s with hg'
  have cg : ContinuousWithinAt g' (Icc 0 1) q := by
    refine ContinuousWithinAt.sub (ContinuousWithinAt.add (Continuous.continuousWithinAt (by fun_prop)) ?_) (continuousWithinAt_const.mul (ser_cont (part_nonneg h h0) (part_sum h h0) q ⟨q0.le, q1⟩))
    exact ContinuousAt.continuousWithinAt (ContinuousAt.inv₀ (by fun_prop) (by positivity))
  have gq : g' q < 0 := by simp only [hg']; rw [← inv_pow, ← A]; linarith
  obtain ⟨δ, hδ, k⟩ := Metric.mem_nhdsWithin_iff.mp (cg.eventually_lt_const gq)
  set t := max (q - δ) (q / 2) with ht
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have tq : t < q := max_lt (by linarith) (by linarith)
  -- the force is somewhere nonpositive between
  obtain ⟨s, hs, fs⟩ : ∃ s ∈ Ioo t q, force c P s ≤ 0 := by
    by_contra no
    push Not at no
    have sh := hP.two_shift h t0.le tq.le q1
    rw [g, o, mul_zero, sub_zero, zero_add] at sh
    have := intervalIntegral.intervalIntegral_pos_of_pos_on ((hP.force_sub h t0.le tq.le q1).mul_continuousOn (g := fun s => s - t) (by fun_prop)) (fun s hs => mul_pos (no s hs) (sub_pos.mpr hs.1)) tq
    linarith [G t ⟨t0.le, tq.le.trans q1⟩]
  have s0 : 0 < s := t0.trans hs.1
  have s1 : s < 1 := hs.2.trans_le q1
  have ms : 0 < 1 - m * s := by have := mul_lt_mul_of_pos_left hs.2 m0; linarith
  have neg : g' s < 0 := k ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]; linarith [hs.1, le_max_left (q - δ) (q / 2)], s0.le, s1.le⟩
  have b := bend_trunc h h0 ⟨s0.le, s1⟩ l
  have f : ser (up (up c)) s ≤ up (up c) 0 * ((1 - m * s) ^ 2)⁻¹ := by
    rw [force, line s ⟨s0.le, hs.2.le⟩, mul_pow, mul_inv, ← eq_inv_of_mul_eq_one_left eq1] at fs
    linarith
  have : up (up c) 0 * g' s < 0 := mul_neg_of_pos_of_neg h0 neg
  simp only [hg'] at this
  linarith
end Optimal
end GaussianCenters
#print axioms GaussianCenters.Optimal.low_of_room
