import FiveDigits
/-! **Numerical bounds** for `h₀`, `α`, `a₂`, `a₃`, `a₄` with five to eight centers. -/
open Projection.Law
set_option linter.unusedVariables false
set_option linter.unusedTactic false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The first coefficient for every number of centers. -/
theorem clues_first (h : Simplex r e) : clues e 1 = (r + 1 : ℝ) ^ 3 * brew r 1 0 ^ 2 := by
  have r0 : (r:ℝ) ≠ 0 := by have := h.pos; positivity
  rw [clues_tour h 0, tour_one, pace_1, pace_0_1]
  norm_num [feed, brew_one, Nat.factorial]
  field_simp

/-- The second coefficient for every number of centers. -/
theorem clues_second (h : Simplex r e) (hr : 2 ≤ r) : clues e 2 = (r + 1 : ℝ) ^ 4 * (r - 1) / 8 * brew r 2 0 ^ 2 := by
  have r0 : (r:ℝ) ≠ 0 := by have := h.pos; positivity
  have r1 : (r:ℝ) - 1 ≠ 0 := by have : (2:ℝ) ≤ r := by exact_mod_cast hr
                                linarith
  have c : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [clues_tour h 1, tour_two, pace_2, pace_1_1, pace_0_2, pace_0_11]
  simp only [feed, brew_step, brew_one, Nat.factorial, Nat.sub_zero, c, Nat.reduceAdd]
  push_cast; field_simp; ring

theorem bend_clues (h : Simplex r e) : up (up (chi e)) 0 = clues e 1 := by rw [clues_up h]; simp [up]
theorem part_clues (h : Simplex r e) (j : ℕ) : part (chi e) j = clues e (j + 1) / clues e 1 := by simp only [part, bend_clues h, clues_up h]

theorem quot_btw {t K X Y l u : ℝ} (t0 : 0 < t) (X0 : 0 < X) (hK : K = t * X) (a : l * X ≤ Y) (b : Y ≤ u * X) : l ≤ t * Y / K ∧ t * Y / K ≤ u := by
  rw [hK, mul_div_mul_left _ _ t0.ne']
  exact ⟨(le_div_iff₀ X0).mpr a, (div_le_iff₀ X0).mpr b⟩

theorem const_4 {e : Fin (4 + 1) → Ev 4} (h : Simplex 4 e) : ((422649 / 1000000) ≤ up (up (chi e)) 0 ∧ up (up (chi e)) 0 ≤ (422659 / 1000000)) ∧ ((78869 / 200000) ≤ part (chi e) 1 ∧ part (chi e) 1 ≤ (394359 / 1000000)) ∧ ((27067 / 250000) ≤ part (chi e) 2 ∧ part (chi e) 2 ≤ (10827 / 100000)) ∧ ((65731 / 500000) ≤ part (chi e) 3 ∧ part (chi e) 3 ≤ (32867 / 250000)) ∧ ((11477 / 200000) ≤ part (chi e) 4 ∧ part (chi e) 4 ≤ (57387 / 1000000)) := by
  have t0 : 0 < unitth ^ 2 := pow_pos unitth_pos 2
  have t1 : (1591549 / 10000000) ≤ unitth ^ 2 ∧ unitth ^ 2 ≤ (31831 / 200000) := by have a := unitth_low; have b := unitth_high; norm_num at a b ⊢; exact ⟨a, b⟩
  have g1 := gee_4_1
  have g2 := gee_4_2
  have g3 := gee_4_3
  have g4 := gee_4_4
  set t := unitth ^ 2 with ht
  have t2 := mul_btw t1 t1 (by norm_num) (by norm_num)
  have t3 := mul_btw t2 t1 (by norm_num) (by norm_num)
  have g11 := mul_btw g1 g1 (by norm_num) (by norm_num)
  have m11 := g11
  have g13 := mul_btw g1 g3 (by norm_num) (by norm_num)
  have m13 := mul_btw g13 t1 (by norm_num) (by norm_num)
  have g22 := mul_btw g2 g2 (by norm_num) (by norm_num)
  have m22 := mul_btw g22 t1 (by norm_num) (by norm_num)
  have g24 := mul_btw g2 g4 (by norm_num) (by norm_num)
  have m24 := mul_btw g24 t2 (by norm_num) (by norm_num)
  have g33 := mul_btw g3 g3 (by norm_num) (by norm_num)
  have m33 := mul_btw g33 t2 (by norm_num) (by norm_num)
  have g44 := mul_btw g4 g4 (by norm_num) (by norm_num)
  have m44 := mul_btw g44 t3 (by norm_num) (by norm_num)
  set x11 := gee 4 1 * gee 4 1 with hx11
  set x13 := gee 4 1 * gee 4 3 * t with hx13
  set x22 := gee 4 2 * gee 4 2 * t with hx22
  set x24 := gee 4 2 * gee 4 4 * (t * t) with hx24
  set x33 := gee 4 3 * gee 4 3 * (t * t) with hx33
  set x44 := gee 4 4 * gee 4 4 * ((t * t) * t) with hx44
  have X0 : 0 < 125 * x11 := by have := m11.1; norm_num at this; linarith
  have k1 : clues e 1 = t * (125 * x11) := by
    rw [clues_first h, gee_eq, hx11, ht]; push_cast; ring
  have k2 : clues e 2 = t * ((1875 / 8) * x22) := by
    rw [clues_second h (by norm_num), hx22, ht]; simp only [gee_eq]; push_cast; ring
  have k3 : clues e 3 = t * ((275 / 24) * x11 + (-125 / 6) * x13 + (625 / 6) * x33) := by
    rw [clues_4_3 h, hx11, hx13, hx33, ht]; simp only [gee_eq]; push_cast; ring
  have k4 : clues e 4 = t * ((23125 / 288) * x22 + (-3125 / 288) * x24 + (15625 / 1152) * x44) := by
    rw [clues_4_4 h, hx22, hx24, hx44, ht]; simp only [gee_eq]; push_cast; ring
  have k5 : clues e 5 = t * ((525 / 128) * x11 + (-1375 / 192) * x13 + (233125 / 3456) * x33) := by
    rw [clues_4_5 h, hx11, hx13, hx33, ht]; simp only [gee_eq]; push_cast; ring
  norm_num at m11 m13 m22 m24 m33 m44 t1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bend_clues h, k1]
    have a := mul_btw t1 m11 (by norm_num) (by norm_num)
    norm_num at a ⊢; constructor <;> linarith [a.1, a.2]
  · rw [part_clues h, k2]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k3]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k4]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k5]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])

theorem const_5 {e : Fin (5 + 1) → Ev 5} (h : Simplex 5 e) : ((385391 / 1000000) ≤ up (up (chi e)) 0 ∧ up (up (chi e)) 0 ≤ (6022 / 15625)) ∧ ((243777 / 500000) ≤ part (chi e) 1 ∧ part (chi e) 1 ≤ (121897 / 250000)) ∧ ((1469 / 12500) ≤ part (chi e) 2 ∧ part (chi e) 2 ≤ (4701 / 40000)) ∧ ((147841 / 1000000) ≤ part (chi e) 3 ∧ part (chi e) 3 ≤ (36963 / 250000)) := by
  have t0 : 0 < unitth ^ 2 := pow_pos unitth_pos 2
  have t1 : (1591549 / 10000000) ≤ unitth ^ 2 ∧ unitth ^ 2 ≤ (31831 / 200000) := by have a := unitth_low; have b := unitth_high; norm_num at a b ⊢; exact ⟨a, b⟩
  have g1 := gee_5_1
  have g2 := gee_5_2
  have g3 := gee_5_3
  have g4 := gee_5_4
  set t := unitth ^ 2 with ht
  have t2 := mul_btw t1 t1 (by norm_num) (by norm_num)
  have t3 := mul_btw t2 t1 (by norm_num) (by norm_num)
  have g11 := mul_btw g1 g1 (by norm_num) (by norm_num)
  have m11 := g11
  have g13 := mul_btw g1 g3 (by norm_num) (by norm_num)
  have m13 := mul_btw g13 t1 (by norm_num) (by norm_num)
  have g22 := mul_btw g2 g2 (by norm_num) (by norm_num)
  have m22 := mul_btw g22 t1 (by norm_num) (by norm_num)
  have g24 := mul_btw g2 g4 (by norm_num) (by norm_num)
  have m24 := mul_btw g24 t2 (by norm_num) (by norm_num)
  have g33 := mul_btw g3 g3 (by norm_num) (by norm_num)
  have m33 := mul_btw g33 t2 (by norm_num) (by norm_num)
  have g44 := mul_btw g4 g4 (by norm_num) (by norm_num)
  have m44 := mul_btw g44 t3 (by norm_num) (by norm_num)
  set x11 := gee 5 1 * gee 5 1 with hx11
  set x13 := gee 5 1 * gee 5 3 * t with hx13
  set x22 := gee 5 2 * gee 5 2 * t with hx22
  set x24 := gee 5 2 * gee 5 4 * (t * t) with hx24
  set x33 := gee 5 3 * gee 5 3 * (t * t) with hx33
  set x44 := gee 5 4 * gee 5 4 * ((t * t) * t) with hx44
  have X0 : 0 < 216 * x11 := by have := m11.1; norm_num at this; linarith
  have k1 : clues e 1 = t * (216 * x11) := by
    rw [clues_first h, gee_eq, hx11, ht]; push_cast; ring
  have k2 : clues e 2 = t * (648 * x22) := by
    rw [clues_second h (by norm_num), hx22, ht]; simp only [gee_eq]; push_cast; ring
  have k3 : clues e 3 = t * (18 * x11 + -72 * x13 + 504 * x33) := by
    rw [clues_5_3 h, hx11, hx13, hx33, ht]; simp only [gee_eq]; push_cast; ring
  have k4 : clues e 4 = t * (210 * x22 + -90 * x24 + (297 / 2) * x44) := by
    rw [clues_5_4 h, hx22, hx24, hx44, ht]; simp only [gee_eq]; push_cast; ring
  norm_num at m11 m13 m22 m24 m33 m44 t1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bend_clues h, k1]
    have a := mul_btw t1 m11 (by norm_num) (by norm_num)
    norm_num at a ⊢; constructor <;> linarith [a.1, a.2]
  · rw [part_clues h, k2]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k3]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k4]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])

theorem const_6 {e : Fin (6 + 1) → Ev 6} (h : Simplex 6 e) : ((71103 / 200000) ≤ up (up (chi e)) 0 ∧ up (up (chi e)) 0 ≤ (355541 / 1000000)) ∧ ((114013 / 200000) ≤ part (chi e) 1 ∧ part (chi e) 1 ≤ (114027 / 200000)) ∧ ((66791 / 500000) ≤ part (chi e) 2 ∧ part (chi e) 2 ≤ (33399 / 250000)) ∧ ((158681 / 1000000) ≤ part (chi e) 3 ∧ part (chi e) 3 ≤ (9919 / 62500)) := by
  have t0 : 0 < unitth ^ 2 := pow_pos unitth_pos 2
  have t1 : (1591549 / 10000000) ≤ unitth ^ 2 ∧ unitth ^ 2 ≤ (31831 / 200000) := by have a := unitth_low; have b := unitth_high; norm_num at a b ⊢; exact ⟨a, b⟩
  have g1 := gee_6_1
  have g2 := gee_6_2
  have g3 := gee_6_3
  have g4 := gee_6_4
  set t := unitth ^ 2 with ht
  have t2 := mul_btw t1 t1 (by norm_num) (by norm_num)
  have t3 := mul_btw t2 t1 (by norm_num) (by norm_num)
  have g11 := mul_btw g1 g1 (by norm_num) (by norm_num)
  have m11 := g11
  have g13 := mul_btw g1 g3 (by norm_num) (by norm_num)
  have m13 := mul_btw g13 t1 (by norm_num) (by norm_num)
  have g22 := mul_btw g2 g2 (by norm_num) (by norm_num)
  have m22 := mul_btw g22 t1 (by norm_num) (by norm_num)
  have g24 := mul_btw g2 g4 (by norm_num) (by norm_num)
  have m24 := mul_btw g24 t2 (by norm_num) (by norm_num)
  have g33 := mul_btw g3 g3 (by norm_num) (by norm_num)
  have m33 := mul_btw g33 t2 (by norm_num) (by norm_num)
  have g44 := mul_btw g4 g4 (by norm_num) (by norm_num)
  have m44 := mul_btw g44 t3 (by norm_num) (by norm_num)
  set x11 := gee 6 1 * gee 6 1 with hx11
  set x13 := gee 6 1 * gee 6 3 * t with hx13
  set x22 := gee 6 2 * gee 6 2 * t with hx22
  set x24 := gee 6 2 * gee 6 4 * (t * t) with hx24
  set x33 := gee 6 3 * gee 6 3 * (t * t) with hx33
  set x44 := gee 6 4 * gee 6 4 * ((t * t) * t) with hx44
  have X0 : 0 < 343 * x11 := by have := m11.1; norm_num at this; linarith
  have k1 : clues e 1 = t * (343 * x11) := by
    rw [clues_first h, gee_eq, hx11, ht]; push_cast; ring
  have k2 : clues e 2 = t * ((12005 / 8) * x22) := by
    rw [clues_second h (by norm_num), hx22, ht]; simp only [gee_eq]; push_cast; ring
  have k3 : clues e 3 = t * ((637 / 24) * x11 + (-1715 / 9) * x13 + (48020 / 27) * x33) := by
    rw [clues_6_3 h, hx11, hx13, hx33, ht]; simp only [gee_eq]; push_cast; ring
  have k4 : clues e 4 = t * ((403025 / 864) * x22 + (-60025 / 144) * x24 + (84035 / 96) * x44) := by
    rw [clues_6_4 h, hx22, hx24, hx44, ht]; simp only [gee_eq]; push_cast; ring
  norm_num at m11 m13 m22 m24 m33 m44 t1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bend_clues h, k1]
    have a := mul_btw t1 m11 (by norm_num) (by norm_num)
    norm_num at a ⊢; constructor <;> linarith [a.1, a.2]
  · rw [part_clues h, k2]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k3]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])
  · rw [part_clues h, k4]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m44.1, m44.2])

theorem const_7 {e : Fin (7 + 1) → Ev 7} (h : Simplex 7 e) : ((41359 / 125000) ≤ up (up (chi e)) 0 ∧ up (up (chi e)) 0 ≤ (330913 / 1000000)) ∧ ((32211 / 50000) ≤ part (chi e) 1 ∧ part (chi e) 1 ≤ (644347 / 1000000)) ∧ ((154471 / 1000000) ≤ part (chi e) 2 ∧ part (chi e) 2 ≤ (154501 / 1000000)) ∧ ((20747 / 125000) ≤ part (chi e) 3 ∧ part (chi e) 3 ≤ (166017 / 1000000)) ∧ ((104123 / 1000000) ≤ part (chi e) 4 ∧ part (chi e) 4 ≤ (4171 / 40000)) := by
  have t0 : 0 < unitth ^ 2 := pow_pos unitth_pos 2
  have t1 : (1591549 / 10000000) ≤ unitth ^ 2 ∧ unitth ^ 2 ≤ (31831 / 200000) := by have a := unitth_low; have b := unitth_high; norm_num at a b ⊢; exact ⟨a, b⟩
  have g1 := gee_7_1
  have g2 := gee_7_2
  have g3 := gee_7_3
  have g4 := gee_7_4
  have g5 := gee_7_5
  set t := unitth ^ 2 with ht
  have t2 := mul_btw t1 t1 (by norm_num) (by norm_num)
  have t3 := mul_btw t2 t1 (by norm_num) (by norm_num)
  have t4 := mul_btw t3 t1 (by norm_num) (by norm_num)
  have g11 := mul_btw g1 g1 (by norm_num) (by norm_num)
  have m11 := g11
  have g13 := mul_btw g1 g3 (by norm_num) (by norm_num)
  have m13 := mul_btw g13 t1 (by norm_num) (by norm_num)
  have g15 := mul_btw g1 g5 (by norm_num) (by norm_num)
  have m15 := mul_btw g15 t2 (by norm_num) (by norm_num)
  have g22 := mul_btw g2 g2 (by norm_num) (by norm_num)
  have m22 := mul_btw g22 t1 (by norm_num) (by norm_num)
  have g24 := mul_btw g2 g4 (by norm_num) (by norm_num)
  have m24 := mul_btw g24 t2 (by norm_num) (by norm_num)
  have g33 := mul_btw g3 g3 (by norm_num) (by norm_num)
  have m33 := mul_btw g33 t2 (by norm_num) (by norm_num)
  have g35 := mul_btw g3 g5 (by norm_num) (by norm_num)
  have m35 := mul_btw g35 t3 (by norm_num) (by norm_num)
  have g44 := mul_btw g4 g4 (by norm_num) (by norm_num)
  have m44 := mul_btw g44 t3 (by norm_num) (by norm_num)
  have g55 := mul_btw g5 g5 (by norm_num) (by norm_num)
  have m55 := mul_btw g55 t4 (by norm_num) (by norm_num)
  set x11 := gee 7 1 * gee 7 1 with hx11
  set x13 := gee 7 1 * gee 7 3 * t with hx13
  set x15 := gee 7 1 * gee 7 5 * (t * t) with hx15
  set x22 := gee 7 2 * gee 7 2 * t with hx22
  set x24 := gee 7 2 * gee 7 4 * (t * t) with hx24
  set x33 := gee 7 3 * gee 7 3 * (t * t) with hx33
  set x35 := gee 7 3 * gee 7 5 * ((t * t) * t) with hx35
  set x44 := gee 7 4 * gee 7 4 * ((t * t) * t) with hx44
  set x55 := gee 7 5 * gee 7 5 * (((t * t) * t) * t) with hx55
  have X0 : 0 < 512 * x11 := by have := m11.1; norm_num at this; linarith
  have k1 : clues e 1 = t * (512 * x11) := by
    rw [clues_first h, gee_eq, hx11, ht]; push_cast; ring
  have k2 : clues e 2 = t * (3072 * x22) := by
    rw [clues_second h (by norm_num), hx22, ht]; simp only [gee_eq]; push_cast; ring
  have k3 : clues e 3 = t * ((112 / 3) * x11 + (-1280 / 3) * x13 + 5120 * x33) := by
    rw [clues_7_3 h, hx11, hx13, hx33, ht]; simp only [gee_eq]; push_cast; ring
  have k4 : clues e 4 = t * ((8320 / 9) * x22 + (-12800 / 9) * x24 + (33280 / 9) * x44) := by
    rw [clues_7_4 h, hx22, hx24, hx44, ht]; simp only [gee_eq]; push_cast; ring
  have k5 : clues e 5 = t * ((57 / 5) * x11 + (-404 / 3) * x13 + (96 / 5) * x15 + (87380 / 27) * x33 + (-3392 / 3) * x35 + (6912 / 5) * x55) := by
    rw [clues_7_5 h, hx11, hx13, hx15, hx33, hx35, hx55, ht]; simp only [gee_eq]; push_cast; ring
  norm_num at m11 m13 m15 m22 m24 m33 m35 m44 m55 t1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [bend_clues h, k1]
    have a := mul_btw t1 m11 (by norm_num) (by norm_num)
    norm_num at a ⊢; constructor <;> linarith [a.1, a.2]
  · rw [part_clues h, k2]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2])
  · rw [part_clues h, k3]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2])
  · rw [part_clues h, k4]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2])
  · rw [part_clues h, k5]
    exact quot_btw t0 X0 k1 (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2]) (by linarith [m11.1, m11.2, m13.1, m13.2, m15.1, m15.2, m22.1, m22.2, m24.1, m24.2, m33.1, m33.2, m35.1, m35.2, m44.1, m44.2, m55.1, m55.2])

end GaussianCenters
#print axioms GaussianCenters.const_7
