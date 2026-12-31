import FiveMills
/-! **Nine and more centers**: `1 < h₀ + α`. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Law
open scoped Topology ENNReal NNReal
set_option linter.unusedVariables false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

theorem even_upper {v : ℝ} (v0 : 0 ≤ v) (v2 : v ≤ 2) : even_ser v ≤ ∑ l ∈ Finset.range 8, 1 / (odds (l + 1) : ℝ) * v ^ l + 2 * (1 / (odds 9 : ℝ) * v ^ 8) := by
  have t0 (l : ℕ) : 0 ≤ 1 / (odds (l + 1) : ℝ) * v ^ l := by positivity
  have b (k : ℕ) : 1 / (odds (8 + k + 1) : ℝ) * v ^ (8 + k) ≤ 1 / (odds 9 : ℝ) * v ^ 8 * (1 / 2) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have o : (0:ℝ) < odds (8 + k + 1) := by exact_mod_cast odds_pos _
      have e : 1 / (odds (8 + (k + 1) + 1) : ℝ) * v ^ (8 + (k + 1)) = 1 / (odds (8 + k + 1) : ℝ) * v ^ (8 + k) * (v / (2 * (8 + k + 1) + 1)) := by
        rw [show 8 + (k + 1) + 1 = (8 + k + 1) + 1 by ring, show 8 + (k + 1) = 8 + k + 1 by ring, odds, pow_succ]
        push_cast; field_simp
      have h : v / (2 * (8 + k + 1) + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0:ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      rw [e, pow_succ ((1:ℝ) / 2) k, ← mul_assoc]
      exact mul_le_mul ih h (by positivity) (by positivity)
  have := (geo_tail (M := 8) t0 (by norm_num) (by norm_num) b).2
  rw [even_ser]
  refine this.trans (le_of_eq ?_)
  ring

/-- The numerical condition for a large ratio. -/
theorem mill_num {v s E K : ℝ} (v0 : 0 < v) (v2 : v ≤ 2) (s0 : 0 ≤ s) (hs : 62832 / 10000 * v ≤ s ^ 2)
    (hE : ∑ m ∈ Finset.range 9, (v / 2) ^ m / m.factorial + (v / 2) ^ 9 * (9 + 1) / ((9 : ℕ).factorial * 9) ≤ E)
    (hK : s * E + 2 * v * (∑ l ∈ Finset.range 8, 1 / (odds (l + 1) : ℝ) * v ^ l + 2 * (1 / (odds 9 : ℝ) * v ^ 8)) ≤ K) : 2 * √v ≤ K * mill √v := by
  have q0 : 0 < √v := Real.sqrt_pos.mpr v0
  have q2 : √v ^ 2 = v := Real.sq_sqrt v0.le
  have b0 := bell_pos √v
  have c0 := cdf_pos √v
  have a1 : √(2 * Real.pi) * √v ≤ s := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨s0, le_trans ?_ hs⟩
    have := Real.pi_lt_d4; norm_num at this
    nlinarith
  have a2 : Real.exp (v / 2) ≤ E := by
    have := Real.exp_bound' (x := v / 2) (by positivity) (by linarith) (n := 9) (by norm_num)
    push_cast at this hE; exact this.trans hE
  have a3 : √(2 * Real.pi) * √v * Real.exp (v / 2) * bell √v = √v := by
    rw [bell_eq, q2, neg_div, Real.exp_neg]
    have := Real.exp_pos (v / 2)
    field_simp
  have a4 : √v ≤ s * E * bell √v := a3.symm.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul a1 a2 (Real.exp_pos _).le s0) b0.le)
  have a5 : cdf √v = 1 / 2 + bell √v * (√v * even_ser v) := by
    have := psi_eq √v
    rw [q2, psi] at this; linarith
  have a6 := even_upper v0.le v2
  have a7 : 2 * √v * cdf √v = √v + 2 * v * even_ser v * bell √v := by
    rw [a5]
    linear_combination 2 * bell √v * even_ser v * q2
  rw [mill, mul_div_assoc', le_div_iff₀ c0, a7]
  have a8 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a6 (show 0 ≤ 2 * v by positivity)) b0.le
  have a9 := mul_le_mul_of_nonneg_right hK b0.le
  rw [add_mul] at a9
  linarith

theorem lean_clues (h : Simplex r e) (hr : 2 ≤ r) : lean3 (chi e) = (r + 1 : ℝ) * (r - 1) / 8 * brew r 2 0 ^ 2 / brew r 1 0 ^ 2 := by
  have b := (brew_pos r 1).ne'
  have g0 : 0 < up (up (chi e)) 0 := by rw [bend_clues h, clues_first h]; have := brew_pos r 1; positivity
  rw [lean_part (chi_curve h) g0, part_clues h, clues_first h, clues_second h hr]
  field_simp

/-- The third constant through the mean of the tilted law. -/
theorem lean_ge (h : Simplex r e) (hr : 2 ≤ r) {v : ℝ} (v0 : 0 < v) (m : 2 * √v ≤ (r - 1) * mill √v) : (r + 1 : ℝ) * v / (2 * (r - 1)) ≤ lean3 (chi e) := by
  have r1 : (0:ℝ) < r - 1 := by have : (2:ℝ) ≤ r := by exact_mod_cast hr
                                linarith
  have b := brew_pos r 1
  have c : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have m1 : 2 * brew r 1 1 = (r - 1) * brew r 2 0 := by rw [brew_one, c]; push_cast; ring
  have a := mean_above hr m
  have k : (2 * (√v * brew r 1 0)) ^ 2 ≤ ((r - 1) * brew r 2 0) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt v0.le, mul_pow] at k
  rw [lean_clues h hr, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ (r + 1) / 4 by positivity)
  nlinarith

theorem heft_nonneg (p i : ℕ) : 0 ≤ heft p (2 * i) :=
  integral_nonneg fun x => mul_nonneg (pow_nonneg (bell_pos x).le p) ((even_two_mul i).pow_nonneg _)

theorem heft_next (p i : ℕ) : heft p (2 * (i + 1)) ≤ heft p (2 * i) / 4 := by
  rw [heft, heft, ← integral_div]
  refine integral_mono (heft_int p _) ((heft_int p _).div_const 4) fun x => ?_
  have a : psi x ^ 2 ≤ 1 / 4 := by
    have := sq_le_sq' (abs_le.mp (psi_abs x)).1 (abs_le.mp (psi_abs x)).2; norm_num at this ⊢; exact this
  have b : 0 ≤ bell x ^ p * psi x ^ (2 * i) := mul_nonneg (pow_nonneg (bell_pos x).le p) ((even_two_mul i).pow_nonneg _)
  change bell x ^ p * psi x ^ (2 * (i + 1)) ≤ bell x ^ p * psi x ^ (2 * i) / 4
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
  nlinarith [mul_le_mul_of_nonneg_left a b]

theorem heft_nine (p : ℕ) : heft p 9 = 0 := heft_odd p 4
theorem heft_eleven (p : ℕ) : heft p 11 = 0 := heft_odd p 5
theorem heft_thirteen (p : ℕ) : heft p 13 = 0 := heft_odd p 6

theorem bend_gee (h : Simplex r e) : up (up (chi e)) 0 = (r + 1 : ℝ) ^ 3 * unitth ^ 2 * gee r 1 ^ 2 := by
  rw [bend_clues h, clues_first h, gee_eq]; ring

theorem bend_low (h : Simplex r e) {l : ℝ} (l0 : 0 ≤ l) (hl : l ≤ gee r 1) : (r + 1 : ℝ) ^ 3 * (1591549 / 10000000) * l ^ 2 ≤ up (up (chi e)) 0 := by
  rw [bend_gee h]
  exact mul_le_mul (mul_le_mul_of_nonneg_left unitth_low (by positivity)) (pow_le_pow_left₀ l0 hl 2) (by positivity) (mul_nonneg (by positivity) (sq_nonneg _))

theorem gee_8_1 : (516989 / 10000000) ≤ gee 8 1 ∧ gee 8 1 ≤ (258517 / 5000000) := by
  have e : brew 8 1 0 = (1 / 128) * heft 1 0 + (21 / 32) * heft 1 2 + (35 / 8) * heft 1 4 + (7 / 2) * heft 1 6 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1, b3.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2, b3.2]
theorem gee_8_2 : (194799 / 5000000) ≤ gee 8 2 ∧ gee 8 2 ≤ (19481 / 500000) := by
  have e : brew 8 2 0 = (1 / 64) * heft 2 0 + (15 / 16) * heft 2 2 + (15 / 4) * heft 2 4 + 1 * heft 2 6 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_2_0
  have b1 := a_2_1
  have b2 := a_2_2
  have b3 := a_2_3
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1, b3.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2, b3.2]
theorem gee_9_1 : (427533 / 10000000) ≤ gee 9 1 ∧ gee 9 1 ≤ (429143 / 10000000) := by
  have e : brew 9 1 0 = (1 / 256) * heft 1 0 + (7 / 16) * heft 1 2 + (35 / 8) * heft 1 4 + 7 * heft 1 6 + 1 * heft 1 8 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 : 0 ≤ heft 1 8 ∧ heft 1 8 ≤ heft 1 6 / 4 := ⟨heft_nonneg 1 4, heft_next 1 3⟩
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1, b3.1, b3.1, b4.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2, b3.2, b3.2, b4.2]
theorem gee_9_2 : (149403 / 5000000) ≤ gee 9 2 ∧ gee 9 2 ≤ (29883 / 1000000) := by
  have e : brew 9 2 0 = (1 / 128) * heft 2 0 + (21 / 32) * heft 2 2 + (35 / 8) * heft 2 4 + (7 / 2) * heft 2 6 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_2_0
  have b1 := a_2_1
  have b2 := a_2_2
  have b3 := a_2_3
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1, b3.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2, b3.2]
theorem gee_low_10 : (356897 / 10000000) ≤ gee 10 1 := by
  have e : brew 10 1 0 = (1 / 512) * heft 1 0 + (9 / 32) * heft 1 2 + (63 / 16) * heft 1 4 + (21 / 2) * heft 1 6 + (9 / 2) * heft 1 8 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 := heft_nonneg 1 4
  norm_num at b4
  rw [gee, le_div_iff₀ (pow_pos unitth_pos 1), e]; linarith [b0.1, b1.1, b2.1, b3.1]
theorem gee_low_11 : (74421 / 2500000) ≤ gee 11 1 := by
  have e : brew 11 1 0 = (1 / 1024) * heft 1 0 + (45 / 256) * heft 1 2 + (105 / 32) * heft 1 4 + (105 / 8) * heft 1 6 + (45 / 4) * heft 1 8 + 1 * heft 1 10 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 := heft_nonneg 1 4
  have b5 := heft_nonneg 1 5
  norm_num at b4 b5
  rw [gee, le_div_iff₀ (pow_pos unitth_pos 1), e]; linarith [b0.1, b1.1, b2.1, b3.1]
theorem gee_low_12 : (245907 / 10000000) ≤ gee 12 1 := by
  have e : brew 12 1 0 = (1 / 2048) * heft 1 0 + (55 / 512) * heft 1 2 + (165 / 64) * heft 1 4 + (231 / 16) * heft 1 6 + (165 / 8) * heft 1 8 + (11 / 2) * heft 1 10 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 := heft_nonneg 1 4
  have b5 := heft_nonneg 1 5
  norm_num at b4 b5
  rw [gee, le_div_iff₀ (pow_pos unitth_pos 1), e]; linarith [b0.1, b1.1, b2.1, b3.1]
theorem gee_low_13 : (24989 / 1250000) ≤ gee 13 1 := by
  have e : brew 13 1 0 = (1 / 4096) * heft 1 0 + (33 / 512) * heft 1 2 + (495 / 256) * heft 1 4 + (231 / 16) * heft 1 6 + (495 / 16) * heft 1 8 + (33 / 2) * heft 1 10 + 1 * heft 1 12 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 := heft_nonneg 1 4
  have b5 := heft_nonneg 1 5
  have b6 := heft_nonneg 1 6
  norm_num at b4 b5 b6
  rw [gee, le_div_iff₀ (pow_pos unitth_pos 1), e]; linarith [b0.1, b1.1, b2.1, b3.1]
theorem gee_low_14 : (159339 / 10000000) ≤ gee 14 1 := by
  have e : brew 14 1 0 = (1 / 8192) * heft 1 0 + (39 / 1024) * heft 1 2 + (715 / 512) * heft 1 4 + (429 / 32) * heft 1 6 + (1287 / 32) * heft 1 8 + (143 / 4) * heft 1 10 + (13 / 2) * heft 1 12 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 := heft_nonneg 1 4
  have b5 := heft_nonneg 1 5
  have b6 := heft_nonneg 1 6
  norm_num at b4 b5 b6
  rw [gee, le_div_iff₀ (pow_pos unitth_pos 1), e]; linarith [b0.1, b1.1, b2.1, b3.1]
theorem gee_low_15 : (24859 / 2000000) ≤ gee 15 1 := by
  have e : brew 15 1 0 = (1 / 16384) * heft 1 0 + (91 / 4096) * heft 1 2 + (1001 / 1024) * heft 1 4 + (3003 / 256) * heft 1 6 + (3003 / 64) * heft 1 8 + (1001 / 16) * heft 1 10 + (91 / 4) * heft 1 12 + 1 * heft 1 14 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven, heft_nine, heft_eleven, heft_thirteen]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  have b4 := heft_nonneg 1 4
  have b5 := heft_nonneg 1 5
  have b6 := heft_nonneg 1 6
  have b7 := heft_nonneg 1 7
  norm_num at b4 b5 b6 b7
  rw [gee, le_div_iff₀ (pow_pos unitth_pos 1), e]; linarith [b0.1, b1.1, b2.1, b3.1]

/-- **Nine and more centers.** -/
theorem sum_large (h : Simplex r e) (hr : 8 ≤ r) : 1 < up (up (chi e)) 0 + lean3 (chi e) := by
  rcases le_or_gt 19 r with big | small
  · have R : (19:ℝ) ≤ r := by exact_mod_cast big
    have m := mill_num (v := 2) (s := (709 / 200)) (E := (27183 / 10000)) (K := 18) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
    have mp : 0 ≤ mill √(2:ℝ) := div_nonneg (bell_pos _).le (cdf_nonneg _)
    have a := lean_ge h (by omega) (v := 2) (by norm_num) (m.trans (mul_le_mul_of_nonneg_right (by linarith) mp))
    have b : 1 < (r + 1 : ℝ) * 2 / (2 * (r - 1)) := by rw [lt_div_iff₀ (by linarith)]; linarith
    have c := (chi_curve h).bend_nonneg le_rfl
    rw [ser_zero] at c
    linarith
  · interval_cases r
    · have g1 := gee_8_1
      have g2 := gee_8_2
      have a := bend_low h (by norm_num) g1.1
      have b : (17791 / 25000) ≤ lean3 (chi e) := by
        rw [lean_clues h (by norm_num), le_div_iff₀ (pow_pos (brew_pos _ _) 2), gee_eq, gee_eq]
        have t0 := unitth_low
        have t1 : 0 < unitth ^ 2 := pow_pos unitth_pos 2
        have s1 : gee 8 1 ^ 2 ≤ (258517 / 5000000) ^ 2 := pow_le_pow_left₀ (le_trans (by norm_num) g1.1) g1.2 2
        have s2 : (194799 / 5000000) ^ 2 ≤ gee 8 2 ^ 2 := pow_le_pow_left₀ (by norm_num) g2.1 2
        have s3 := mul_le_mul t0 s2 (by positivity) t1.le
        have s4 : (17791 / 25000) * gee 8 1 ^ 2 ≤ 63 / 8 * (unitth ^ 2 * gee 8 2 ^ 2) := by norm_num at s1 s3 ⊢; linarith
        have s5 := mul_le_mul_of_nonneg_right s4 t1.le
        norm_num at s5 ⊢; nlinarith
      norm_num at a b ⊢; linarith
    · have g1 := gee_9_1
      have g2 := gee_9_2
      have a := bend_low h (by norm_num) g1.1
      have b : (1929 / 2500) ≤ lean3 (chi e) := by
        rw [lean_clues h (by norm_num), le_div_iff₀ (pow_pos (brew_pos _ _) 2), gee_eq, gee_eq]
        have t0 := unitth_low
        have t1 : 0 < unitth ^ 2 := pow_pos unitth_pos 2
        have s1 : gee 9 1 ^ 2 ≤ (429143 / 10000000) ^ 2 := pow_le_pow_left₀ (le_trans (by norm_num) g1.1) g1.2 2
        have s2 : (149403 / 5000000) ^ 2 ≤ gee 9 2 ^ 2 := pow_le_pow_left₀ (by norm_num) g2.1 2
        have s3 := mul_le_mul t0 s2 (by positivity) t1.le
        have s4 : (1929 / 2500) * gee 9 1 ^ 2 ≤ 80 / 8 * (unitth ^ 2 * gee 9 2 ^ 2) := by norm_num at s1 s3 ⊢; linarith
        have s5 := mul_le_mul_of_nonneg_right s4 t1.le
        norm_num at s5 ⊢; nlinarith
      norm_num at a b ⊢; linarith
    · have a := bend_low h (by norm_num) gee_low_10
      have m := mill_num (v := (61 / 50)) (s := (2769 / 1000)) (E := (3681 / 2000)) (K := 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have b := lean_ge h (by norm_num) (v := (61 / 50)) (by norm_num) (by norm_num at m ⊢; exact m)
      norm_num at a b ⊢; linarith
    · have a := bend_low h (by norm_num) gee_low_11
      have m := mill_num (v := (13 / 10)) (s := (1429 / 500)) (E := (4789 / 2500)) (K := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have b := lean_ge h (by norm_num) (v := (13 / 10)) (by norm_num) (by norm_num at m ⊢; exact m)
      norm_num at a b ⊢; linarith
    · have a := bend_low h (by norm_num) gee_low_12
      have m := mill_num (v := (7 / 5)) (s := (1483 / 500)) (E := (10069 / 5000)) (K := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have b := lean_ge h (by norm_num) (v := (7 / 5)) (by norm_num) (by norm_num at m ⊢; exact m)
      norm_num at a b ⊢; linarith
    · have a := bend_low h (by norm_num) gee_low_13
      have m := mill_num (v := (3 / 2)) (s := (307 / 100)) (E := (21171 / 10000)) (K := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have b := lean_ge h (by norm_num) (v := (3 / 2)) (by norm_num) (by norm_num at m ⊢; exact m)
      norm_num at a b ⊢; linarith
    · have a := bend_low h (by norm_num) gee_low_14
      have m := mill_num (v := (3 / 2)) (s := (307 / 100)) (E := (21171 / 10000)) (K := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have b := lean_ge h (by norm_num) (v := (3 / 2)) (by norm_num) (by norm_num at m ⊢; exact m)
      norm_num at a b ⊢; linarith
    · have a := bend_low h (by norm_num) gee_low_15
      have m := mill_num (v := (17 / 10)) (s := (3269 / 1000)) (E := (23397 / 10000)) (K := 14) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have b := lean_ge h (by norm_num) (v := (17 / 10)) (by norm_num) (by norm_num at m ⊢; exact m)
      norm_num at a b ⊢; linarith
    · have m := mill_num (v := (179 / 100)) (s := (1677 / 500)) (E := (12237 / 5000)) (K := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have mp : 0 ≤ mill √(179 / 100 : ℝ) := div_nonneg (bell_pos _).le (cdf_nonneg _)
      have b := lean_ge h (by norm_num) (v := 179 / 100) (by norm_num) (m.trans (mul_le_mul_of_nonneg_right (by norm_num) mp))
      have c := (chi_curve h).bend_nonneg le_rfl
      rw [ser_zero] at c
      norm_num at b ⊢; linarith
    · have m := mill_num (v := (179 / 100)) (s := (1677 / 500)) (E := (12237 / 5000)) (K := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have mp : 0 ≤ mill √(179 / 100 : ℝ) := div_nonneg (bell_pos _).le (cdf_nonneg _)
      have b := lean_ge h (by norm_num) (v := 179 / 100) (by norm_num) (m.trans (mul_le_mul_of_nonneg_right (by norm_num) mp))
      have c := (chi_curve h).bend_nonneg le_rfl
      rw [ser_zero] at c
      norm_num at b ⊢; linarith
    · have m := mill_num (v := (179 / 100)) (s := (1677 / 500)) (E := (12237 / 5000)) (K := 15) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, odds])
      have mp : 0 ≤ mill √(179 / 100 : ℝ) := div_nonneg (bell_pos _).le (cdf_nonneg _)
      have b := lean_ge h (by norm_num) (v := 179 / 100) (by norm_num) (m.trans (mul_le_mul_of_nonneg_right (by norm_num) mp))
      have c := (chi_curve h).bend_nonneg le_rfl
      rw [ser_zero] at c
      norm_num at b ⊢; linarith

theorem low_large (h : Simplex r e) (hr : 8 ≤ r) {P : ℝ → ℝ} (hP : Optimal (chi e) P) : up (up (chi e)) 0 * P 0 ^ 2 < 1 := by
  have g0 : 0 < up (up (chi e)) 0 := by rw [bend_clues h, clues_first h]; have := brew_pos r 1; positivity
  have b1 := brew_pos r 1
  have b2 := brew_pos r 2
  have r1 : (0:ℝ) < r - 1 := by have : (8:ℝ) ≤ r := by exact_mod_cast hr
                                linarith
  have l0 : 0 < lean3 (chi e) := by rw [lean_clues h (by omega)]; positivity
  refine hP.low_of_large (chi_curve h) g0 ?_ (slope_one h) (sum_large h hr)
  have : up (up (chi e)) 1 = lean3 (chi e) * (2 * up (up (chi e)) 0) := by rw [lean3]; field_simp
  rw [this]; positivity

/-- **The second assertion of Theorem 1** for five and more centers. -/
theorem five_costly (h : Simplex r e) (hr : 4 ≤ r) : Costly e := by
  refine below_costly h fun P hP => ?_
  rcases le_or_gt 8 r with big | small
  · exact low_large h big hP
  · interval_cases r
    · exact low_4 h hP
    · exact low_5 h hP
    · exact low_6 h hP
    · exact low_7 h hP
end GaussianCenters
#print axioms GaussianCenters.five_costly
