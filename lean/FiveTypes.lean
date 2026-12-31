import FiveTally
/-! **The first coefficients as quadratic forms** in the integrals `∫ φ^{p+1} Φ^{r-p}`. -/
open Projection.Law
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace GaussianCenters

theorem herm_two (x : ℝ) : herm 2 x = x ^ 2 - 1 := by rw [herm_succ, herm_one, herm_zero]; push_cast; ring
theorem herm_three (x : ℝ) : herm 3 x = x ^ 3 - 3 * x := by rw [herm_succ, herm_two, herm_one]; push_cast; ring
theorem herm_four (x : ℝ) : herm 4 x = x ^ 4 - 6 * x ^ 2 + 3 := by rw [herm_succ, herm_three, herm_two]; push_cast; ring
theorem herm_five (x : ℝ) : herm 5 x = x ^ 5 - 10 * x ^ 3 + 15 * x := by rw [herm_succ, herm_four, herm_three]; push_cast; ring

theorem pace_1 (r : ℕ) : pace r 1 ([] : List ℕ) = feed [0, 1] (brew r 0) ^ 2 := tone_brew r 1 _ [] [0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_1 (r : ℕ) : pace r 0 ([1] : List ℕ) = feed [-1] (brew r 1) ^ 2 := tone_brew r 0 _ [0] [-1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2 (r : ℕ) : pace r 2 ([] : List ℕ) = feed [-1, 0, 1] (brew r 0) ^ 2 := tone_brew r 2 _ [] [-1, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_1 (r : ℕ) : pace r 1 ([1] : List ℕ) = feed [0, -1] (brew r 1) ^ 2 := tone_brew r 1 _ [0] [0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_2 (r : ℕ) : pace r 0 ([2] : List ℕ) = feed [0, -1] (brew r 1) ^ 2 := tone_brew r 0 _ [1] [0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_11 (r : ℕ) : pace r 0 ([1, 1] : List ℕ) = feed [1] (brew r 2) ^ 2 := tone_brew r 0 _ [0, 0] [1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_3 (r : ℕ) : pace r 3 ([] : List ℕ) = feed [0, -3, 0, 1] (brew r 0) ^ 2 := tone_brew r 3 _ [] [0, -3, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2_1 (r : ℕ) : pace r 2 ([1] : List ℕ) = feed [1, 0, -1] (brew r 1) ^ 2 := tone_brew r 2 _ [0] [1, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_2 (r : ℕ) : pace r 1 ([2] : List ℕ) = feed [0, 0, -1] (brew r 1) ^ 2 := tone_brew r 1 _ [1] [0, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_11 (r : ℕ) : pace r 1 ([1, 1] : List ℕ) = feed [0, 1] (brew r 2) ^ 2 := tone_brew r 1 _ [0, 0] [0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_3 (r : ℕ) : pace r 0 ([3] : List ℕ) = feed [1, 0, -1] (brew r 1) ^ 2 := tone_brew r 0 _ [2] [1, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_21 (r : ℕ) : pace r 0 ([2, 1] : List ℕ) = feed [0, 1] (brew r 2) ^ 2 := tone_brew r 0 _ [1, 0] [0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_111 (r : ℕ) : pace r 0 ([1, 1, 1] : List ℕ) = feed [-1] (brew r 3) ^ 2 := tone_brew r 0 _ [0, 0, 0] [-1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_4 (r : ℕ) : pace r 4 ([] : List ℕ) = feed [3, 0, -6, 0, 1] (brew r 0) ^ 2 := tone_brew r 4 _ [] [3, 0, -6, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_3_1 (r : ℕ) : pace r 3 ([1] : List ℕ) = feed [0, 3, 0, -1] (brew r 1) ^ 2 := tone_brew r 3 _ [0] [0, 3, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2_2 (r : ℕ) : pace r 2 ([2] : List ℕ) = feed [0, 1, 0, -1] (brew r 1) ^ 2 := tone_brew r 2 _ [1] [0, 1, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2_11 (r : ℕ) : pace r 2 ([1, 1] : List ℕ) = feed [-1, 0, 1] (brew r 2) ^ 2 := tone_brew r 2 _ [0, 0] [-1, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_3 (r : ℕ) : pace r 1 ([3] : List ℕ) = feed [0, 1, 0, -1] (brew r 1) ^ 2 := tone_brew r 1 _ [2] [0, 1, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_21 (r : ℕ) : pace r 1 ([2, 1] : List ℕ) = feed [0, 0, 1] (brew r 2) ^ 2 := tone_brew r 1 _ [1, 0] [0, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_111 (r : ℕ) : pace r 1 ([1, 1, 1] : List ℕ) = feed [0, -1] (brew r 3) ^ 2 := tone_brew r 1 _ [0, 0, 0] [0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_4 (r : ℕ) : pace r 0 ([4] : List ℕ) = feed [0, 3, 0, -1] (brew r 1) ^ 2 := tone_brew r 0 _ [3] [0, 3, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_31 (r : ℕ) : pace r 0 ([3, 1] : List ℕ) = feed [-1, 0, 1] (brew r 2) ^ 2 := tone_brew r 0 _ [2, 0] [-1, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_22 (r : ℕ) : pace r 0 ([2, 2] : List ℕ) = feed [0, 0, 1] (brew r 2) ^ 2 := tone_brew r 0 _ [1, 1] [0, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_211 (r : ℕ) : pace r 0 ([2, 1, 1] : List ℕ) = feed [0, -1] (brew r 3) ^ 2 := tone_brew r 0 _ [1, 0, 0] [0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_1111 (r : ℕ) : pace r 0 ([1, 1, 1, 1] : List ℕ) = feed [1] (brew r 4) ^ 2 := tone_brew r 0 _ [0, 0, 0, 0] [1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_5 (r : ℕ) : pace r 5 ([] : List ℕ) = feed [0, 15, 0, -10, 0, 1] (brew r 0) ^ 2 := tone_brew r 5 _ [] [0, 15, 0, -10, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_4_1 (r : ℕ) : pace r 4 ([1] : List ℕ) = feed [-3, 0, 6, 0, -1] (brew r 1) ^ 2 := tone_brew r 4 _ [0] [-3, 0, 6, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_3_2 (r : ℕ) : pace r 3 ([2] : List ℕ) = feed [0, 0, 3, 0, -1] (brew r 1) ^ 2 := tone_brew r 3 _ [1] [0, 0, 3, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_3_11 (r : ℕ) : pace r 3 ([1, 1] : List ℕ) = feed [0, -3, 0, 1] (brew r 2) ^ 2 := tone_brew r 3 _ [0, 0] [0, -3, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2_3 (r : ℕ) : pace r 2 ([3] : List ℕ) = feed [-1, 0, 2, 0, -1] (brew r 1) ^ 2 := tone_brew r 2 _ [2] [-1, 0, 2, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2_21 (r : ℕ) : pace r 2 ([2, 1] : List ℕ) = feed [0, -1, 0, 1] (brew r 2) ^ 2 := tone_brew r 2 _ [1, 0] [0, -1, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_2_111 (r : ℕ) : pace r 2 ([1, 1, 1] : List ℕ) = feed [1, 0, -1] (brew r 3) ^ 2 := tone_brew r 2 _ [0, 0, 0] [1, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_4 (r : ℕ) : pace r 1 ([4] : List ℕ) = feed [0, 0, 3, 0, -1] (brew r 1) ^ 2 := tone_brew r 1 _ [3] [0, 0, 3, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_31 (r : ℕ) : pace r 1 ([3, 1] : List ℕ) = feed [0, -1, 0, 1] (brew r 2) ^ 2 := tone_brew r 1 _ [2, 0] [0, -1, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_22 (r : ℕ) : pace r 1 ([2, 2] : List ℕ) = feed [0, 0, 0, 1] (brew r 2) ^ 2 := tone_brew r 1 _ [1, 1] [0, 0, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_211 (r : ℕ) : pace r 1 ([2, 1, 1] : List ℕ) = feed [0, 0, -1] (brew r 3) ^ 2 := tone_brew r 1 _ [1, 0, 0] [0, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_1_1111 (r : ℕ) : pace r 1 ([1, 1, 1, 1] : List ℕ) = feed [0, 1] (brew r 4) ^ 2 := tone_brew r 1 _ [0, 0, 0, 0] [0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_5 (r : ℕ) : pace r 0 ([5] : List ℕ) = feed [-3, 0, 6, 0, -1] (brew r 1) ^ 2 := tone_brew r 0 _ [4] [-3, 0, 6, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_41 (r : ℕ) : pace r 0 ([4, 1] : List ℕ) = feed [0, -3, 0, 1] (brew r 2) ^ 2 := tone_brew r 0 _ [3, 0] [0, -3, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_32 (r : ℕ) : pace r 0 ([3, 2] : List ℕ) = feed [0, -1, 0, 1] (brew r 2) ^ 2 := tone_brew r 0 _ [2, 1] [0, -1, 0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_311 (r : ℕ) : pace r 0 ([3, 1, 1] : List ℕ) = feed [1, 0, -1] (brew r 3) ^ 2 := tone_brew r 0 _ [2, 0, 0] [1, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_221 (r : ℕ) : pace r 0 ([2, 2, 1] : List ℕ) = feed [0, 0, -1] (brew r 3) ^ 2 := tone_brew r 0 _ [1, 1, 0] [0, 0, -1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_2111 (r : ℕ) : pace r 0 ([2, 1, 1, 1] : List ℕ) = feed [0, 1] (brew r 4) ^ 2 := tone_brew r 0 _ [1, 0, 0, 0] [0, 1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring
theorem pace_0_11111 (r : ℕ) : pace r 0 ([1, 1, 1, 1, 1] : List ℕ) = feed [-1] (brew r 5) ^ 2 := tone_brew r 0 _ [0, 0, 0, 0, 0] [-1] rfl fun x => by simp only [horner, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, herm_zero, herm_one, herm_two, herm_three, herm_four, herm_five]; ring

theorem clues_4_3 {e : Fin (4 + 1) → Ev 4} (h : Simplex 4 e) : clues e 3 = (275 / 24) * (brew 4 1 0 * brew 4 1 0) + (-125 / 6) * (brew 4 1 0 * brew 4 3 0) + (625 / 6) * (brew 4 3 0 * brew 4 3 0) := by
  rw [clues_tour h 2, tour_three]
  simp only [pace_3, pace_2_1, pace_1_2, pace_1_11, pace_0_3, pace_0_21, pace_0_111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_4_4 {e : Fin (4 + 1) → Ev 4} (h : Simplex 4 e) : clues e 4 = (23125 / 288) * (brew 4 2 0 * brew 4 2 0) + (-3125 / 288) * (brew 4 2 0 * brew 4 4 0) + (15625 / 1152) * (brew 4 4 0 * brew 4 4 0) := by
  rw [clues_tour h 3, tour_four]
  simp only [pace_4, pace_3_1, pace_2_2, pace_2_11, pace_1_3, pace_1_21, pace_1_111, pace_0_4, pace_0_31, pace_0_22, pace_0_211, pace_0_1111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_4_5 {e : Fin (4 + 1) → Ev 4} (h : Simplex 4 e) : clues e 5 = (525 / 128) * (brew 4 1 0 * brew 4 1 0) + (-1375 / 192) * (brew 4 1 0 * brew 4 3 0) + (233125 / 3456) * (brew 4 3 0 * brew 4 3 0) := by
  rw [clues_tour h 4, tour_five]
  simp only [pace_5, pace_4_1, pace_3_2, pace_3_11, pace_2_3, pace_2_21, pace_2_111, pace_1_4, pace_1_31, pace_1_22, pace_1_211, pace_1_1111, pace_0_5, pace_0_41, pace_0_32, pace_0_311, pace_0_221, pace_0_2111, pace_0_11111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_5_3 {e : Fin (5 + 1) → Ev 5} (h : Simplex 5 e) : clues e 3 = 18 * (brew 5 1 0 * brew 5 1 0) + -72 * (brew 5 1 0 * brew 5 3 0) + 504 * (brew 5 3 0 * brew 5 3 0) := by
  rw [clues_tour h 2, tour_three]
  simp only [pace_3, pace_2_1, pace_1_2, pace_1_11, pace_0_3, pace_0_21, pace_0_111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_5_4 {e : Fin (5 + 1) → Ev 5} (h : Simplex 5 e) : clues e 4 = 210 * (brew 5 2 0 * brew 5 2 0) + -90 * (brew 5 2 0 * brew 5 4 0) + (297 / 2) * (brew 5 4 0 * brew 5 4 0) := by
  rw [clues_tour h 3, tour_four]
  simp only [pace_4, pace_3_1, pace_2_2, pace_2_11, pace_1_3, pace_1_21, pace_1_111, pace_0_4, pace_0_31, pace_0_22, pace_0_211, pace_0_1111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_6_3 {e : Fin (6 + 1) → Ev 6} (h : Simplex 6 e) : clues e 3 = (637 / 24) * (brew 6 1 0 * brew 6 1 0) + (-1715 / 9) * (brew 6 1 0 * brew 6 3 0) + (48020 / 27) * (brew 6 3 0 * brew 6 3 0) := by
  rw [clues_tour h 2, tour_three]
  simp only [pace_3, pace_2_1, pace_1_2, pace_1_11, pace_0_3, pace_0_21, pace_0_111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_6_4 {e : Fin (6 + 1) → Ev 6} (h : Simplex 6 e) : clues e 4 = (403025 / 864) * (brew 6 2 0 * brew 6 2 0) + (-60025 / 144) * (brew 6 2 0 * brew 6 4 0) + (84035 / 96) * (brew 6 4 0 * brew 6 4 0) := by
  rw [clues_tour h 3, tour_four]
  simp only [pace_4, pace_3_1, pace_2_2, pace_2_11, pace_1_3, pace_1_21, pace_1_111, pace_0_4, pace_0_31, pace_0_22, pace_0_211, pace_0_1111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_7_3 {e : Fin (7 + 1) → Ev 7} (h : Simplex 7 e) : clues e 3 = (112 / 3) * (brew 7 1 0 * brew 7 1 0) + (-1280 / 3) * (brew 7 1 0 * brew 7 3 0) + 5120 * (brew 7 3 0 * brew 7 3 0) := by
  rw [clues_tour h 2, tour_three]
  simp only [pace_3, pace_2_1, pace_1_2, pace_1_11, pace_0_3, pace_0_21, pace_0_111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_7_4 {e : Fin (7 + 1) → Ev 7} (h : Simplex 7 e) : clues e 4 = (8320 / 9) * (brew 7 2 0 * brew 7 2 0) + (-12800 / 9) * (brew 7 2 0 * brew 7 4 0) + (33280 / 9) * (brew 7 4 0 * brew 7 4 0) := by
  rw [clues_tour h 3, tour_four]
  simp only [pace_4, pace_3_1, pace_2_2, pace_2_11, pace_1_3, pace_1_21, pace_1_111, pace_0_4, pace_0_31, pace_0_22, pace_0_211, pace_0_1111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

theorem clues_7_5 {e : Fin (7 + 1) → Ev 7} (h : Simplex 7 e) : clues e 5 = (57 / 5) * (brew 7 1 0 * brew 7 1 0) + (-404 / 3) * (brew 7 1 0 * brew 7 3 0) + (96 / 5) * (brew 7 1 0 * brew 7 5 0) + (87380 / 27) * (brew 7 3 0 * brew 7 3 0) + (-3392 / 3) * (brew 7 3 0 * brew 7 5 0) + (6912 / 5) * (brew 7 5 0 * brew 7 5 0) := by
  rw [clues_tour h 4, tour_five]
  simp only [pace_5, pace_4_1, pace_3_2, pace_3_11, pace_2_3, pace_2_21, pace_2_111, pace_1_4, pace_1_31, pace_1_22, pace_1_211, pace_1_1111, pace_0_5, pace_0_41, pace_0_32, pace_0_311, pace_0_221, pace_0_2111, pace_0_11111]
  norm_num [feed, brew_step, brew_one, Nat.factorial]
  ring

end GaussianCenters
#print axioms GaussianCenters.clues_7_5
