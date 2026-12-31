import FiveRoom
/-! **Five to eight centers**: the optimal profile starts below `1/√h₀`. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Law
open scoped Topology ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace GaussianCenters

theorem part_zero {c : ℕ → ℝ} (h0 : 0 < up (up c) 0) : part c 0 = 1 := by
  have e : up (up c) 0 = up c 1 := by simp [up]
  rw [part, zero_add, ← e, div_self h0.ne']

theorem low_4 {e : Fin (4 + 1) → Ev 4} (h : Simplex 4 e) {P : ℝ → ℝ} (hP : Optimal (chi e) P) : up (up (chi e)) 0 * P 0 ^ 2 < 1 := by
  have cu := chi_curve h
  have K := const_4 h
  obtain ⟨⟨hl, hu⟩, a1, a2, a3, a4⟩ := K
  have h0 : 0 < up (up (chi e)) 0 := lt_of_lt_of_le (by norm_num) hl
  have pz := part_zero h0
  have lp := lean_part cu h0
  set α := part (chi e) 1 with hα
  set a := part (chi e) 2 with ha
  set b := part (chi e) 3 with hb
  set c := part (chi e) 4 with hc
  set g := up (up (chi e)) 0 with hg
  have m1 := mul_btw a1 a1 (by norm_num) (by norm_num)
  have m2 := mul_btw a1 a2 (by norm_num) (by norm_num)
  have m3 := mul_btw a1 a3 (by norm_num) (by norm_num)
  have m4 := mul_btw m1 a1 (by norm_num) (by norm_num)
  have m5 := mul_btw m1 a2 (by norm_num) (by norm_num)
  have m6 := mul_btw m1 a3 (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 m1 m2 m3 m4 m5 m6 a4
  refine hP.low_of_room cu h0 ?_ (slope_one h) ?_ ?_
  · rw [← mul_pos_iff_of_pos_left (show (0:ℝ) < 1 / (2 * g) by positivity)]
    have : lean3 (chi e) = 1 / (2 * g) * up (up (chi e)) 1 := by rw [lean3, ← hg]; ring
    rw [← this, lp]; linarith [a1.1]
  · rw [lp]; nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2]
  · intro q hq x x1 x2 x3
    obtain ⟨q0, q1⟩ := hq
    rw [lp] at x1
    have y1 : α * q < 1 := by nlinarith [a1.1, a1.2]
    have p : 0 < 1 - α * q := by linarith
    have u1 : 1 / (1 - α * q) ≤ x := (div_le_iff₀ p).mpr x1
    have u2 : x ≤ 1 / g := (le_div_iff₀ h0).mpr x2
    have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0.le q1
    have q3 : q ^ 3 ≤ 1 := pow_le_one₀ q0.le q1
    have q4 : q ^ 4 ≤ 1 := pow_le_one₀ q0.le q1
    have t1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ α by linarith [a1.1])
    have t2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ a by linarith [a2.1])
    have t3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ b by linarith [a3.1])
    have top : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + (1 / g) ^ 2 < 5 * (1 / g) := by
      refine high_end (A := (236597 / 100000)) (B := (236603 / 100000)) ?_ ?_ ?_ ?_
      · rw [le_div_iff₀ h0]; linarith
      · rw [div_le_iff₀ h0]; linarith
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2]
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2]
    refine ⟨4, ?_⟩
    have su : ∑ j ∈ Finset.range 4, (((4 : ℕ) : ℝ) - j) * part (chi e) j * q ^ j = 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pz, ← hα, ← ha, ← hb]; push_cast; ring
    rw [su]
    have goal : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + x ^ 2 < 5 * x := by
      rcases le_total q (9 / 10) with s | s
      · refine between u1 u2 (low_four q0 y1 ?_) top
        have B := bern_three (a := 2 * (α ^ 2 - a)) (b := (4 * (α * a) - b - 3 * α ^ 3) * (9 / 10)) (c := (2 * (α * b) - 2 * (α ^ 2 * a)) * (81 / 100)) (d := (-(α ^ 2 * b)) * (729 / 1000)) (q := q * (10 / 9)) (by linarith) (by linarith) (by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2]) (by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2]) (by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2]) (by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2])
        convert B using 1; ring
      · have xs := x3 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pz, ← hα, ← ha, ← hb, ← hc] at xs
        have cell (s t m : ℝ) (s0 : 0 ≤ s) (hs : s ≤ q) (ht : q ≤ t) (hm : m ≤ 1 + (78869 / 200000) * s + (27067 / 250000) * s ^ 2 + (65731 / 500000) * s ^ 3 + (11477 / 200000) * s ^ 4) (f : 4 + 3 * (394359 / 1000000) * t + 2 * (10827 / 100000) * t ^ 2 + (32867 / 250000) * t ^ 3 + m ^ 2 < 5 * m) : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + x ^ 2 < 5 * x := by
          have t0 : 0 ≤ t := s0.trans (hs.trans ht)
          have s2 : s ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ s0 hs 2
          have t2 : q ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ q0.le ht 2
          have s3 : s ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ s0 hs 3
          have t3 : q ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ q0.le ht 3
          have s4 : s ^ 4 ≤ q ^ 4 := pow_le_pow_left₀ s0 hs 4
          have t4 : q ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ q0.le ht 4
          have mx : m ≤ x := by
            have e1 := mul_le_mul a1.1 hs s0 (by linarith [a1.1])
            have e2 := mul_le_mul a2.1 s2 (by positivity) (by linarith [a2.1])
            have e3 := mul_le_mul a3.1 s3 (by positivity) (by linarith [a3.1])
            have e4 := mul_le_mul a4.1 s4 (by positivity) (by linarith [a4.1])
            norm_num at xs e1 e2 e3 e4 hm ⊢; linarith
          refine between mx u2 ?_ top
          have e1 := mul_le_mul a1.2 ht q0.le (by norm_num)
          have e2 := mul_le_mul a2.2 t2 (by positivity) (by norm_num)
          have e3 := mul_le_mul a3.2 t3 (by positivity) (by norm_num)
          norm_num at e1 e2 e3 f ⊢; linarith
        rcases le_total q (37 / 40) with s1 | s1
        · exact cell (9 / 10) (37 / 40) (157609 / 100000) (by norm_num) s s1 (by norm_num) (by norm_num)
        · rcases le_total q (19 / 20) with s2 | s2
          · exact cell (37 / 40) (19 / 20) (80173 / 50000) (by norm_num) s1 s2 (by norm_num) (by norm_num)
          · rcases le_total q (39 / 40) with s3 | s3
            · exact cell (19 / 20) (39 / 40) (163179 / 100000) (by norm_num) s2 s3 (by norm_num) (by norm_num)
            · exact cell (39 / 40) 1 (166111 / 100000) (by norm_num) s3 q1 (by norm_num) (by norm_num)
    norm_num at goal ⊢; exact goal

theorem low_5 {e : Fin (5 + 1) → Ev 5} (h : Simplex 5 e) {P : ℝ → ℝ} (hP : Optimal (chi e) P) : up (up (chi e)) 0 * P 0 ^ 2 < 1 := by
  have cu := chi_curve h
  have K := const_5 h
  obtain ⟨⟨hl, hu⟩, a1, a2, a3⟩ := K
  have h0 : 0 < up (up (chi e)) 0 := lt_of_lt_of_le (by norm_num) hl
  have pz := part_zero h0
  have lp := lean_part cu h0
  set α := part (chi e) 1 with hα
  set a := part (chi e) 2 with ha
  set b := part (chi e) 3 with hb
  set g := up (up (chi e)) 0 with hg
  have m1 := mul_btw a1 a1 (by norm_num) (by norm_num)
  have m2 := mul_btw a1 a2 (by norm_num) (by norm_num)
  have m3 := mul_btw a1 a3 (by norm_num) (by norm_num)
  have m4 := mul_btw m1 a1 (by norm_num) (by norm_num)
  have m5 := mul_btw m1 a2 (by norm_num) (by norm_num)
  have m6 := mul_btw m1 a3 (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 m1 m2 m3 m4 m5 m6
  refine hP.low_of_room cu h0 ?_ (slope_one h) ?_ ?_
  · rw [← mul_pos_iff_of_pos_left (show (0:ℝ) < 1 / (2 * g) by positivity)]
    have : lean3 (chi e) = 1 / (2 * g) * up (up (chi e)) 1 := by rw [lean3, ← hg]; ring
    rw [← this, lp]; linarith [a1.1]
  · rw [lp]; nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
  · intro q hq x x1 x2 x3
    obtain ⟨q0, q1⟩ := hq
    rw [lp] at x1
    have y1 : α * q < 1 := by nlinarith [a1.1, a1.2]
    have p : 0 < 1 - α * q := by linarith
    have u1 : 1 / (1 - α * q) ≤ x := (div_le_iff₀ p).mpr x1
    have u2 : x ≤ 1 / g := (le_div_iff₀ h0).mpr x2
    have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0.le q1
    have q3 : q ^ 3 ≤ 1 := pow_le_one₀ q0.le q1
    have q4 : q ^ 4 ≤ 1 := pow_le_one₀ q0.le q1
    have t1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ α by linarith [a1.1])
    have t2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ a by linarith [a2.1])
    have t3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ b by linarith [a3.1])
    have top : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + (1 / g) ^ 2 < 5 * (1 / g) := by
      refine high_end (A := (51893 / 20000)) (B := (259477 / 100000)) ?_ ?_ ?_ ?_
      · rw [le_div_iff₀ h0]; linarith
      · rw [div_le_iff₀ h0]; linarith
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
    refine ⟨4, ?_⟩
    have su : ∑ j ∈ Finset.range 4, (((4 : ℕ) : ℝ) - j) * part (chi e) j * q ^ j = 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pz, ← hα, ← ha, ← hb]; push_cast; ring
    rw [su]
    have goal : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + x ^ 2 < 5 * x := by
      refine between u1 u2 (low_four q0 y1 (bern_three q0.le q1 ?_ ?_ ?_ ?_)) top <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
    norm_num at goal ⊢; exact goal

theorem low_6 {e : Fin (6 + 1) → Ev 6} (h : Simplex 6 e) {P : ℝ → ℝ} (hP : Optimal (chi e) P) : up (up (chi e)) 0 * P 0 ^ 2 < 1 := by
  have cu := chi_curve h
  have K := const_6 h
  obtain ⟨⟨hl, hu⟩, a1, a2, a3⟩ := K
  have h0 : 0 < up (up (chi e)) 0 := lt_of_lt_of_le (by norm_num) hl
  have pz := part_zero h0
  have lp := lean_part cu h0
  set α := part (chi e) 1 with hα
  set a := part (chi e) 2 with ha
  set b := part (chi e) 3 with hb
  set g := up (up (chi e)) 0 with hg
  have m1 := mul_btw a1 a1 (by norm_num) (by norm_num)
  have m2 := mul_btw a1 a2 (by norm_num) (by norm_num)
  have m3 := mul_btw a1 a3 (by norm_num) (by norm_num)
  have m4 := mul_btw m1 a1 (by norm_num) (by norm_num)
  have m5 := mul_btw m1 a2 (by norm_num) (by norm_num)
  have m6 := mul_btw m1 a3 (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 m1 m2 m3 m4 m5 m6
  refine hP.low_of_room cu h0 ?_ (slope_one h) ?_ ?_
  · rw [← mul_pos_iff_of_pos_left (show (0:ℝ) < 1 / (2 * g) by positivity)]
    have : lean3 (chi e) = 1 / (2 * g) * up (up (chi e)) 1 := by rw [lean3, ← hg]; ring
    rw [← this, lp]; linarith [a1.1]
  · rw [lp]; nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
  · intro q hq x x1 x2 x3
    obtain ⟨q0, q1⟩ := hq
    rw [lp] at x1
    have y1 : α * q < 1 := by nlinarith [a1.1, a1.2]
    have p : 0 < 1 - α * q := by linarith
    have u1 : 1 / (1 - α * q) ≤ x := (div_le_iff₀ p).mpr x1
    have u2 : x ≤ 1 / g := (le_div_iff₀ h0).mpr x2
    have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0.le q1
    have q3 : q ^ 3 ≤ 1 := pow_le_one₀ q0.le q1
    have q4 : q ^ 4 ≤ 1 := pow_le_one₀ q0.le q1
    have t1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ α by linarith [a1.1])
    have t2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ a by linarith [a2.1])
    have t3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ b by linarith [a3.1])
    have top : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + (1 / g) ^ 2 < 5 * (1 / g) := by
      refine high_end (A := (281261 / 100000)) (B := (281283 / 100000)) ?_ ?_ ?_ ?_
      · rw [le_div_iff₀ h0]; linarith
      · rw [div_le_iff₀ h0]; linarith
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
    refine ⟨4, ?_⟩
    have su : ∑ j ∈ Finset.range 4, (((4 : ℕ) : ℝ) - j) * part (chi e) j * q ^ j = 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pz, ← hα, ← ha, ← hb]; push_cast; ring
    rw [su]
    have goal : 4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3 + x ^ 2 < 5 * x := by
      refine between u1 u2 (low_four q0 y1 (bern_three q0.le q1 ?_ ?_ ?_ ?_)) top <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2]
    norm_num at goal ⊢; exact goal

theorem low_7 {e : Fin (7 + 1) → Ev 7} (h : Simplex 7 e) {P : ℝ → ℝ} (hP : Optimal (chi e) P) : up (up (chi e)) 0 * P 0 ^ 2 < 1 := by
  have cu := chi_curve h
  have K := const_7 h
  obtain ⟨⟨hl, hu⟩, a1, a2, a3, a4⟩ := K
  have h0 : 0 < up (up (chi e)) 0 := lt_of_lt_of_le (by norm_num) hl
  have pz := part_zero h0
  have lp := lean_part cu h0
  set α := part (chi e) 1 with hα
  set a := part (chi e) 2 with ha
  set b := part (chi e) 3 with hb
  set c := part (chi e) 4 with hc
  set g := up (up (chi e)) 0 with hg
  have m1 := mul_btw a1 a1 (by norm_num) (by norm_num)
  have m2 := mul_btw a1 a2 (by norm_num) (by norm_num)
  have m3 := mul_btw a1 a3 (by norm_num) (by norm_num)
  have m4 := mul_btw m1 a1 (by norm_num) (by norm_num)
  have m5 := mul_btw m1 a2 (by norm_num) (by norm_num)
  have m6 := mul_btw m1 a3 (by norm_num) (by norm_num)
  have m7 := mul_btw a1 a4 (by norm_num) (by norm_num)
  have m8 := mul_btw m1 a4 (by norm_num) (by norm_num)
  norm_num at a1 a2 a3 m1 m2 m3 m4 m5 m6 a4 m7 m8
  refine hP.low_of_room cu h0 ?_ (slope_one h) ?_ ?_
  · rw [← mul_pos_iff_of_pos_left (show (0:ℝ) < 1 / (2 * g) by positivity)]
    have : lean3 (chi e) = 1 / (2 * g) * up (up (chi e)) 1 := by rw [lean3, ← hg]; ring
    rw [← this, lp]; linarith [a1.1]
  · rw [lp]; nlinarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2, m7.1, m7.2, m8.1, m8.2]
  · intro q hq x x1 x2 x3
    obtain ⟨q0, q1⟩ := hq
    rw [lp] at x1
    have y1 : α * q < 1 := by nlinarith [a1.1, a1.2]
    have p : 0 < 1 - α * q := by linarith
    have u1 : 1 / (1 - α * q) ≤ x := (div_le_iff₀ p).mpr x1
    have u2 : x ≤ 1 / g := (le_div_iff₀ h0).mpr x2
    have q2 : q ^ 2 ≤ 1 := pow_le_one₀ q0.le q1
    have q3 : q ^ 3 ≤ 1 := pow_le_one₀ q0.le q1
    have q4 : q ^ 4 ≤ 1 := pow_le_one₀ q0.le q1
    have t1 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ α by linarith [a1.1])
    have t2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ a by linarith [a2.1])
    have t3 := mul_le_mul_of_nonneg_left q3 (show 0 ≤ b by linarith [a3.1])
    have t4 := mul_le_mul_of_nonneg_left q4 (show 0 ≤ c by linarith [a4.1])
    have top : 5 + 4 * α * q + 3 * a * q ^ 2 + 2 * b * q ^ 3 + c * q ^ 4 + (1 / g) ^ 2 < 6 * (1 / g) := by
      refine high_end (A := (151097 / 50000)) (B := (37779 / 12500)) ?_ ?_ ?_ ?_
      · rw [le_div_iff₀ h0]; linarith
      · rw [div_le_iff₀ h0]; linarith
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2, m7.1, m7.2, m8.1, m8.2]
      · norm_num; linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2, m7.1, m7.2, m8.1, m8.2]
    refine ⟨5, ?_⟩
    have su : ∑ j ∈ Finset.range 5, (((5 : ℕ) : ℝ) - j) * part (chi e) j * q ^ j = 5 + 4 * α * q + 3 * a * q ^ 2 + 2 * b * q ^ 3 + c * q ^ 4 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pz, ← hα, ← ha, ← hb, ← hc]; push_cast; ring
    rw [su]
    have goal : 5 + 4 * α * q + 3 * a * q ^ 2 + 2 * b * q ^ 3 + c * q ^ 4 + x ^ 2 < 6 * x := by
      refine between u1 u2 (low_five q0 y1 (bern_four q0.le q1 ?_ ?_ ?_ ?_ ?_)) top <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, m4.1, m4.2, m5.1, m5.2, m6.1, m6.2, a4.1, a4.2, m7.1, m7.2, m8.1, m8.2]
    norm_num at goal ⊢; exact goal

end GaussianCenters
#print axioms GaussianCenters.low_4
#print axioms GaussianCenters.low_7
