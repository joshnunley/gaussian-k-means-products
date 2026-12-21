import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Testing at a preimage of z bounds the squared norm of the predictor. -/
theorem inverse_test {x : ℝ} (h : x^2 ≤ x) : 0 ≤ x ∧ x ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (1-x)]

theorem kernel_test (x z : E) (h : gram z x ≤ 0) : inner ℝ z x = 0 := by
  unfold gram at h
  nlinarith

def complete (d n : E) := d + √(1-‖d‖^2) • n

theorem complete_unit (d n : E) (hh : inner ℝ d n = 0)
    (hn : ‖n‖ = 1) (hd : ‖d‖^2 ≤ 1) : ‖complete d n‖^2 = 1 := by
  unfold complete
  rw [norm_add_sq_real, real_inner_smul_right, hh, norm_smul, Real.norm_eq_abs,
      hn, mul_one, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hd)]
  ring

theorem complete_pair (d n w : E) (hw : inner ℝ n w = 0) :
    inner ℝ (complete d n) w = inner ℝ d w := by
  simp [complete, inner_add_left, real_inner_smul_left, hw]

theorem remove_old (v y w : E) (h : ‖v‖ = 1) :
    inner ℝ (y - inner ℝ v y • v) (w - inner ℝ v w • v) =
    inner ℝ y w - inner ℝ v y * inner ℝ v w := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, h, real_inner_comm v y]
  ring

theorem remove_old_orthogonal (v y : E) (h : ‖v‖ = 1) :
    inner ℝ v (y - inner ℝ v y • v) = 0 := by
  simp [inner_sub_right, real_inner_smul_right, h]

theorem one_more_prediction (a b : E) (h : inner ℝ a b = 0) :
    ‖a‖^2 ≤ ‖a+b‖^2 := by
  rw [norm_add_sq_real,h]
  nlinarith [sq_nonneg ‖b‖]

theorem block_constraint {C c old : ℝ} (hc : old+c ≤ C)
    {used : ℝ} (hu : used ≤ c) : old+used ≤ C := by linarith

theorem block_score {d k r : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hk : 0 ≤ k) :
    r * (√d * √(k/r)) = √r * √(d*k) := by
  rw [Real.sqrt_div hk, Real.sqrt_mul hd]
  have hp := Real.sqrt_pos_of_pos hr
  field_simp
  rw [Real.sq_sqrt hr.le]; ring

end FiveCenters

#print axioms FiveCenters.inverse_test
#print axioms FiveCenters.kernel_test
#print axioms FiveCenters.complete_unit
#print axioms FiveCenters.complete_pair
#print axioms FiveCenters.remove_old
#print axioms FiveCenters.remove_old_orthogonal
#print axioms FiveCenters.one_more_prediction
#print axioms FiveCenters.block_constraint
#print axioms FiveCenters.block_score
