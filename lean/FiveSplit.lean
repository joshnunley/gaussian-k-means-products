import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear predictor gains at least c² times the newly exposed Gram. -/
theorem linear_increment (x v : E) {a c prev next : ℝ}
    (gain : prev + c^2 * gram (a • v) x ≤ next)
    {s : ℝ} (old : s ≤ prev) :
    s + gram ((c*a) • v) x ≤ next := by
  rw [gram_scale, mul_pow, mul_assoc]
  rw [gram_scale] at gain
  linarith

/-- The old last pairing is kept intact on the first part of a split row. -/
theorem improved_last (v z : E) {t a b c : ℝ}
    (ha : 1-a = t*b) (hb : 0 < b)
    (small : t * inner ℝ v z < a*c*‖v‖^2) :
    inner ℝ v z < inner ℝ (a • v) z + inner ℝ (b • v) ((c*a) • v) := by
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linear_combination b * small + inner ℝ v z * ha

theorem half_angle {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/2) :
    let a := (1-t^2)/(1+t^2)
    let b := 2*t/(1+t^2)
    a^2+b^2 = 1 ∧ 1-a=t*b ∧ 0 < b ∧ 1/2 ≤ a := by
  dsimp
  have hd : 0 < 1+t^2 := by positivity
  refine ⟨?_, ?_, by positivity, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [le_div_iff₀ hd]
    nlinarith

theorem last_parameter {z d : ℝ} (hd : 0 < d) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ t*z < d/2 := by
  have hp : 0 < 2*(|z|+1) := by positivity
  let t := min (1/2) (d/(2*(|z|+1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hd hp)
  have hle : t * (2*(|z|+1)) ≤ d := (le_div_iff₀ hp).mp (min_le_right _ _)
  exact ⟨t,ht,min_le_left _ _,by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self z) ht.le]⟩

theorem split_gain (v z : E) (hv : v ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ inner ℝ v z <
      inner ℝ (a • v) z + inner ℝ (b • v) ((c*a) • v) := by
  have := norm_pos_iff.mpr hv
  have hd : 0 < c*‖v‖^2 := by positivity
  obtain ⟨t,ht,hu,hm⟩ := last_parameter (z := inner ℝ v z) hd
  obtain ⟨he,ha,hb,hl⟩ := half_angle ht hu
  refine ⟨_,_,he,improved_last v z ha hb ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hl hd.le]

end FiveCenters

#print axioms FiveCenters.linear_increment
#print axioms FiveCenters.improved_last
#print axioms FiveCenters.half_angle
#print axioms FiveCenters.last_parameter
#print axioms FiveCenters.split_gain
