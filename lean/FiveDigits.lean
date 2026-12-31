import FiveTypes
/-! **Numerical bounds** for the constants with five to eight centers. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Law
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

theorem unitth_low : (1591549 / 10000000 : ℝ) ≤ unitth ^ 2 := by
  rw [unitth_sq, le_inv_comm₀ (by norm_num) (by positivity)]
  have := Real.pi_lt_d6; norm_num at this ⊢; linarith
theorem unitth_high : unitth ^ 2 ≤ (159155 / 1000000 : ℝ) := by
  rw [unitth_sq, inv_le_comm₀ (by positivity) (by norm_num)]
  have := Real.pi_gt_d6; norm_num at this ⊢; linarith

theorem root_low {n s : ℝ} (n0 : 0 < n) (h : s ^ 2 * n ≤ 1) : s ≤ 1 / √n := by
  rw [le_div_iff₀ (Real.sqrt_pos.mpr n0)]
  have : (s * √n) ^ 2 ≤ 1 ^ 2 := by rw [mul_pow, Real.sq_sqrt n0.le]; linarith
  exact le_of_sq_le_sq this zero_le_one
theorem root_high {n s : ℝ} (n0 : 0 < n) (s0 : 0 ≤ s) (h : 1 ≤ s ^ 2 * n) : 1 / √n ≤ s := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr n0)]
  have : 1 ^ 2 ≤ (s * √n) ^ 2 := by rw [mul_pow, Real.sq_sqrt n0.le]; linarith
  exact le_of_sq_le_sq this (by positivity)

/-- The numerical check for one integral. -/
def fine (p i M : ℕ) (L U lo hi s t : ℚ) : Prop := (1 ≤ i ∧ fits p i M L U) ∧ (0 ≤ L ∧ 0 ≤ U ∧ 0 ≤ s ∧ 0 ≤ t) ∧ (s ^ 2 * ((p + 2 * i : ℕ) + 1) ≤ 1 ∧ 1 ≤ t ^ 2 * ((p + 2 * i : ℕ) + 1)) ∧
  lo ≤ (1591549 / 10000000) ^ i * s * L ∧ (159155 / 1000000) ^ i * t * U ≤ hi

instance (p i M : ℕ) (L U lo hi s t : ℚ) : Decidable (fine p i M L U lo hi s t) := by unfold fine; infer_instance

theorem fine_bounds {p i M : ℕ} {L U lo hi s t : ℚ} (h : fine p i M L U lo hi s t) : lo * unitth ^ p ≤ heft p (2 * i) ∧ heft p (2 * i) ≤ hi * unitth ^ p := by
  obtain ⟨⟨i1, f⟩, ⟨L0, U0, s0, t0⟩, ⟨hs, ht⟩, hl, hh⟩ := h
  obtain ⟨a, b⟩ := fits_bounds i1 f
  have n0 : (0:ℝ) < (p + 2 * i : ℕ) + 1 := by positivity
  have s0' : (0:ℝ) ≤ s := by exact_mod_cast s0
  have t0' : (0:ℝ) ≤ t := by exact_mod_cast t0
  have L0' : (0:ℝ) ≤ L := by exact_mod_cast L0
  have U0' : (0:ℝ) ≤ U := by exact_mod_cast U0
  have hs' : (s:ℝ) ^ 2 * ((p + 2 * i : ℕ) + 1) ≤ 1 := by exact_mod_cast hs
  have ht' : 1 ≤ (t:ℝ) ^ 2 * ((p + 2 * i : ℕ) + 1) := by exact_mod_cast ht
  have hl' : (lo:ℝ) ≤ (1591549 / 10000000) ^ i * s * L := by have := (Rat.cast_le (K := ℝ)).mpr hl; push_cast at this; exact this
  have hh' : (159155 / 1000000) ^ i * t * U ≤ (hi:ℝ) := by have := (Rat.cast_le (K := ℝ)).mpr hh; push_cast at this; exact this
  have e (x : ℝ) : unitth ^ (p + 2 * i) / √((p + 2 * i : ℕ) + 1) * x = ((unitth ^ 2) ^ i * (1 / √((p + 2 * i : ℕ) + 1)) * x) * unitth ^ p := by
    rw [pow_add, pow_mul]; ring
  have u0 : 0 ≤ unitth ^ p := pow_nonneg unitth_pos.le p
  rw [e] at a b
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right (hl'.trans ?_) u0) a
    refine mul_le_mul_of_nonneg_right ?_ L0'
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) unitth_low i) (root_low n0 hs') s0' (by positivity)
  · refine b.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hh') u0)
    refine mul_le_mul_of_nonneg_right ?_ U0'
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) unitth_high i) (root_high n0 t0' ht') (by positivity) (by positivity)

theorem heft_one (p : ℕ) : heft p 1 = 0 := heft_odd p 0
theorem heft_three (p : ℕ) : heft p 3 = 0 := heft_odd p 1
theorem heft_five (p : ℕ) : heft p 5 = 0 := heft_odd p 2
theorem heft_seven (p : ℕ) : heft p 7 = 0 := heft_odd p 3

theorem mul_btw {x y a b c d : ℝ} (h : a ≤ x ∧ x ≤ b) (h' : c ≤ y ∧ y ≤ d) (a0 : 0 ≤ a) (c0 : 0 ≤ c) : a * c ≤ x * y ∧ x * y ≤ b * d :=
  ⟨mul_le_mul h.1 h'.1 c0 (a0.trans h.1), mul_le_mul h.2 h'.2 (c0.trans h'.1) ((a0.trans h.1).trans h.2)⟩

theorem a_1_0 : ((7071067 / 10000000) : ℝ) * unitth ^ 1 ≤ heft 1 0 ∧ heft 1 0 ≤ ((1767767 / 2500000) : ℝ) * unitth ^ 1 := by
  have u0 : 0 ≤ unitth ^ 1 := pow_nonneg unitth_pos.le _
  have a := root_low (n := (1 : ℕ) + 1) (s := (7071067 / 10000000)) (by positivity) (by norm_num)
  have b := root_high (n := (1 : ℕ) + 1) (s := (1767767 / 2500000)) (by positivity) (by norm_num) (by norm_num)
  have e : heft 1 0 = 1 / √((1 : ℕ) + 1) * unitth ^ 1 := by rw [heft_zero]; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right a u0, mul_le_mul_of_nonneg_right b u0⟩
theorem a_2_0 : ((2886751 / 5000000) : ℝ) * unitth ^ 2 ≤ heft 2 0 ∧ heft 2 0 ≤ ((5773503 / 10000000) : ℝ) * unitth ^ 2 := by
  have u0 : 0 ≤ unitth ^ 2 := pow_nonneg unitth_pos.le _
  have a := root_low (n := (2 : ℕ) + 1) (s := (2886751 / 5000000)) (by positivity) (by norm_num)
  have b := root_high (n := (2 : ℕ) + 1) (s := (5773503 / 10000000)) (by positivity) (by norm_num) (by norm_num)
  have e : heft 2 0 = 1 / √((2 : ℕ) + 1) * unitth ^ 2 := by rw [heft_zero]; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right a u0, mul_le_mul_of_nonneg_right b u0⟩
theorem a_3_0 : ((1 / 2) : ℝ) * unitth ^ 3 ≤ heft 3 0 ∧ heft 3 0 ≤ ((5000001 / 10000000) : ℝ) * unitth ^ 3 := by
  have u0 : 0 ≤ unitth ^ 3 := pow_nonneg unitth_pos.le _
  have a := root_low (n := (3 : ℕ) + 1) (s := (1 / 2)) (by positivity) (by norm_num)
  have b := root_high (n := (3 : ℕ) + 1) (s := (5000001 / 10000000)) (by positivity) (by norm_num) (by norm_num)
  have e : heft 3 0 = 1 / √((3 : ℕ) + 1) * unitth ^ 3 := by rw [heft_zero]; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right a u0, mul_le_mul_of_nonneg_right b u0⟩
theorem a_4_0 : ((894427 / 2000000) : ℝ) * unitth ^ 4 ≤ heft 4 0 ∧ heft 4 0 ≤ ((559017 / 1250000) : ℝ) * unitth ^ 4 := by
  have u0 : 0 ≤ unitth ^ 4 := pow_nonneg unitth_pos.le _
  have a := root_low (n := (4 : ℕ) + 1) (s := (894427 / 2000000)) (by positivity) (by norm_num)
  have b := root_high (n := (4 : ℕ) + 1) (s := (559017 / 1250000)) (by positivity) (by norm_num) (by norm_num)
  have e : heft 4 0 = 1 / √((4 : ℕ) + 1) * unitth ^ 4 := by rw [heft_zero]; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right a u0, mul_le_mul_of_nonneg_right b u0⟩
theorem a_5_0 : ((2041241 / 5000000) : ℝ) * unitth ^ 5 ≤ heft 5 0 ∧ heft 5 0 ≤ ((4082483 / 10000000) : ℝ) * unitth ^ 5 := by
  have u0 : 0 ≤ unitth ^ 5 := pow_nonneg unitth_pos.le _
  have a := root_low (n := (5 : ℕ) + 1) (s := (2041241 / 5000000)) (by positivity) (by norm_num)
  have b := root_high (n := (5 : ℕ) + 1) (s := (4082483 / 10000000)) (by positivity) (by norm_num) (by norm_num)
  have e : heft 5 0 = 1 / √((5 : ℕ) + 1) * unitth ^ 5 := by rw [heft_zero]; ring
  rw [e]
  exact ⟨mul_le_mul_of_nonneg_right a u0, mul_le_mul_of_nonneg_right b u0⟩
theorem a_1_1 : ((382449 / 10000000) : ℝ) * unitth ^ 1 ≤ heft 1 2 ∧ heft 1 2 ≤ ((191229 / 5000000) : ℝ) * unitth ^ 1 := by
  have := fine_bounds (p := 1) (i := 1) (M := 20) (L := (2403 / 5000)) (U := (48061 / 100000)) (lo := (382449 / 10000000)) (hi := (191229 / 5000000)) (s := (1 / 2)) (t := (50000001 / 100000000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_1_2 : ((21593 / 5000000) : ℝ) * unitth ^ 1 ≤ heft 1 4 ∧ heft 1 4 ≤ ((43193 / 10000000) : ℝ) * unitth ^ 1 := by
  have := fine_bounds (p := 1) (i := 2) (M := 34) (L := (20881 / 50000)) (U := (5221 / 12500)) (lo := (21593 / 5000000)) (hi := (43193 / 10000000)) (s := (40824829 / 100000000)) (t := (4082483 / 10000000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_1_3 : ((1559 / 2500000) : ℝ) * unitth ^ 1 ≤ heft 1 6 ∧ heft 1 6 ≤ ((3119 / 5000000) : ℝ) * unitth ^ 1 := by
  have := fine_bounds (p := 1) (i := 3) (M := 56) (L := (43753 / 100000)) (U := (8753 / 20000)) (lo := (1559 / 2500000)) (hi := (3119 / 5000000)) (s := (35355339 / 100000000)) (t := (1767767 / 5000000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_2_1 : ((14511 / 625000) : ℝ) * unitth ^ 2 ≤ heft 2 2 ∧ heft 2 2 ≤ ((46437 / 2000000) : ℝ) * unitth ^ 2 := by
  have := fine_bounds (p := 2) (i := 1) (M := 16) (L := (1631 / 5000)) (U := (32621 / 100000)) (lo := (14511 / 625000)) (hi := (46437 / 2000000)) (s := (44721359 / 100000000)) (t := (559017 / 1250000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_2_2 : ((5277 / 2500000) : ℝ) * unitth ^ 2 ≤ heft 2 4 ∧ heft 2 4 ≤ ((21111 / 10000000) : ℝ) * unitth ^ 2 := by
  have := fine_bounds (p := 2) (i := 2) (M := 26) (L := (689 / 3125)) (U := (441 / 2000)) (lo := (5277 / 2500000)) (hi := (21111 / 10000000)) (s := (37796447 / 100000000)) (t := (1181139 / 3125000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_2_3 : ((321 / 1250000) : ℝ) * unitth ^ 2 ≤ heft 2 6 ∧ heft 2 6 ≤ ((2569 / 10000000) : ℝ) * unitth ^ 2 := by
  have := fine_bounds (p := 2) (i := 3) (M := 40) (L := (1911 / 10000)) (U := (19113 / 100000)) (lo := (321 / 1250000)) (hi := (2569 / 10000000)) (s := (33333333 / 100000000)) (t := (16666667 / 50000000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_3_1 : ((80117 / 5000000) : ℝ) * unitth ^ 3 ≤ heft 3 2 ∧ heft 3 2 ≤ ((160241 / 10000000) : ℝ) * unitth ^ 3 := by
  have := fine_bounds (p := 3) (i := 1) (M := 14) (L := (24661 / 100000)) (U := (12331 / 50000)) (lo := (80117 / 5000000)) (hi := (160241 / 10000000)) (s := (40824829 / 100000000)) (t := (4082483 / 10000000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_3_2 : ((12209 / 10000000) : ℝ) * unitth ^ 3 ≤ heft 3 4 ∧ heft 3 4 ≤ ((12211 / 10000000) : ℝ) * unitth ^ 3 := by
  have := fine_bounds (p := 3) (i := 2) (M := 22) (L := (13633 / 100000)) (U := (6817 / 50000)) (lo := (12209 / 10000000)) (hi := (12211 / 10000000)) (s := (35355339 / 100000000)) (t := (1767767 / 5000000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_4_1 : ((59589 / 5000000) : ℝ) * unitth ^ 4 ≤ heft 4 2 ∧ heft 4 2 ≤ ((23837 / 2000000) : ℝ) * unitth ^ 4 := by
  have := fine_bounds (p := 4) (i := 1) (M := 12) (L := (4953 / 25000)) (U := (19813 / 100000)) (lo := (59589 / 5000000)) (hi := (23837 / 2000000)) (s := (37796447 / 100000000)) (t := (1181139 / 3125000)) (by decide +kernel)
  norm_num at this ⊢; exact this
theorem a_5_1 : ((90031 / 10000000) : ℝ) * unitth ^ 5 ≤ heft 5 2 ∧ heft 5 2 ≤ ((95659 / 10000000) : ℝ) * unitth ^ 5 := by
  have := fine_bounds (p := 5) (i := 1) (M := 12) (L := (4 / 25)) (U := (17 / 100)) (lo := (90031 / 10000000)) (hi := (95659 / 10000000)) (s := (35355339 / 100000000)) (t := (1767767 / 5000000)) (by decide +kernel)
  norm_num at this ⊢; exact this

/-- The normalized integrals. -/
def gee (r p : ℕ) : ℝ := brew r p 0 / unitth ^ p

theorem gee_eq (r p : ℕ) : brew r p 0 = gee r p * unitth ^ p := by rw [gee, div_mul_cancel₀ _ (pow_pos unitth_pos p).ne']

theorem gee_btw {r p : ℕ} {l u : ℝ} (h : l * unitth ^ p ≤ brew r p 0 ∧ brew r p 0 ≤ u * unitth ^ p) : l ≤ gee r p ∧ gee r p ≤ u := by
  have := pow_pos unitth_pos p
  exact ⟨(le_div_iff₀ this).mpr h.1, (div_le_iff₀ this).mpr h.2⟩

theorem gee_4_1 : (364389 / 2500000) ≤ gee 4 1 ∧ gee 4 1 ≤ (1457571 / 10000000) := by
  have e : brew 4 1 0 = (1 / 8) * heft 1 0 + (3 / 2) * heft 1 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_1_0
  have b1 := a_1_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_4_2 : (1675551 / 10000000) ≤ gee 4 2 ∧ gee 4 2 ≤ (1675561 / 10000000) := by
  have e : brew 4 2 0 = (1 / 4) * heft 2 0 + 1 * heft 2 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_2_0
  have b1 := a_2_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_4_3 : (1 / 4) ≤ gee 4 3 ∧ gee 4 3 ≤ (2500001 / 10000000) := by
  have e : brew 4 3 0 = (1 / 2) * heft 3 0 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_3_0
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1]
  · rw [e]; linarith [b0.2]
theorem gee_4_4 : (894427 / 2000000) ≤ gee 4 4 ∧ gee 4 4 ≤ (559017 / 1250000) := by
  have e : brew 4 4 0 = 1 * heft 4 0 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_4_0
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1]
  · rw [e]; linarith [b0.2]
theorem gee_5_1 : (1058801 / 10000000) ≤ gee 5 1 ∧ gee 5 1 ≤ (529411 / 5000000) := by
  have e : brew 5 1 0 = (1 / 16) * heft 1 0 + (3 / 2) * heft 1 2 + 1 * heft 1 4 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2]
theorem gee_5_2 : (1069951 / 10000000) ≤ gee 5 2 ∧ gee 5 2 ≤ (534983 / 5000000) := by
  have e : brew 5 2 0 = (1 / 8) * heft 2 0 + (3 / 2) * heft 2 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_2_0
  have b1 := a_2_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_5_3 : (705117 / 5000000) ≤ gee 5 3 ∧ gee 5 3 ≤ (705121 / 5000000) := by
  have e : brew 5 3 0 = (1 / 4) * heft 3 0 + 1 * heft 3 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_3_0
  have b1 := a_3_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_5_4 : (2236067 / 10000000) ≤ gee 5 4 ∧ gee 5 4 ≤ (559017 / 2500000) := by
  have e : brew 5 4 0 = (1 / 2) * heft 4 0 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_4_0
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1]
  · rw [e]; linarith [b0.2]
theorem gee_5_5 : (2041241 / 5000000) ≤ gee 5 5 ∧ gee 5 5 ≤ (4082483 / 10000000) := by
  have e : brew 5 5 0 = 1 * heft 5 0 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_5_0
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1]
  · rw [e]; linarith [b0.2]
theorem gee_6_1 : (806997 / 10000000) ≤ gee 6 1 ∧ gee 6 1 ≤ (403513 / 5000000) := by
  have e : brew 6 1 0 = (1 / 32) * heft 1 0 + (5 / 4) * heft 1 2 + (5 / 2) * heft 1 4 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2]
theorem gee_6_2 : (146043 / 2000000) ≤ gee 6 2 ∧ gee 6 2 ≤ (730233 / 10000000) := by
  have e : brew 6 2 0 = (1 / 16) * heft 2 0 + (3 / 2) * heft 2 2 + 1 * heft 2 4 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_2_0
  have b1 := a_2_1
  have b2 := a_2_2
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2]
theorem gee_6_3 : (865351 / 10000000) ≤ gee 6 3 ∧ gee 6 3 ≤ (432681 / 5000000) := by
  have e : brew 6 3 0 = (1 / 8) * heft 3 0 + (3 / 2) * heft 3 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_3_0
  have b1 := a_3_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_6_4 : (1237211 / 10000000) ≤ gee 6 4 ∧ gee 6 4 ≤ (1237219 / 10000000) := by
  have e : brew 6 4 0 = (1 / 4) * heft 4 0 + 1 * heft 4 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_4_0
  have b1 := a_4_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_6_5 : (2041241 / 10000000) ≤ gee 6 5 ∧ gee 6 5 ≤ (1020621 / 5000000) := by
  have e : brew 6 5 0 = (1 / 2) * heft 5 0 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_5_0
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1]
  · rw [e]; linarith [b0.2]
theorem gee_7_1 : (318607 / 5000000) ≤ gee 7 1 ∧ gee 7 1 ≤ (159313 / 2500000) := by
  have e : brew 7 1 0 = (1 / 64) * heft 1 0 + (15 / 16) * heft 1 2 + (15 / 4) * heft 1 4 + 1 * heft 1 6 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_1_0
  have b1 := a_1_1
  have b2 := a_1_2
  have b3 := a_1_3
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1, b3.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2, b3.2]
theorem gee_7_2 : (523411 / 10000000) ≤ gee 7 2 ∧ gee 7 2 ≤ (523431 / 10000000) := by
  have e : brew 7 2 0 = (1 / 32) * heft 2 0 + (5 / 4) * heft 2 2 + (5 / 2) * heft 2 4 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_2_0
  have b1 := a_2_1
  have b2 := a_2_2
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2]
theorem gee_7_3 : (28253 / 500000) ≤ gee 7 3 ∧ gee 7 3 ≤ (565073 / 10000000) := by
  have e : brew 7 3 0 = (1 / 16) * heft 3 0 + (3 / 2) * heft 3 2 + 1 * heft 3 4 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_3_0
  have b1 := a_3_1
  have b2 := a_3_2
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1, b2.1]
  · rw [e]; linarith [b0.2, b1.2, b2.2]
theorem gee_7_4 : (737783 / 10000000) ≤ gee 7 4 ∧ gee 7 4 ≤ (147559 / 2000000) := by
  have e : brew 7 4 0 = (1 / 8) * heft 4 0 + (3 / 2) * heft 4 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_4_0
  have b1 := a_4_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
theorem gee_7_5 : (1110651 / 10000000) ≤ gee 7 5 ∧ gee 7 5 ≤ (27907 / 250000) := by
  have e : brew 7 5 0 = (1 / 4) * heft 5 0 + 1 * heft 5 2 := by
    rw [brew_heft]
    norm_num [Finset.sum_range_succ, Nat.choose, heft_one, heft_three, heft_five, heft_seven]
  have b0 := a_5_0
  have b1 := a_5_1
  refine gee_btw ⟨?_, ?_⟩
  · rw [e]; linarith [b0.1, b1.1]
  · rw [e]; linarith [b0.2, b1.2]
end GaussianCenters
#print axioms GaussianCenters.gee_7_1
