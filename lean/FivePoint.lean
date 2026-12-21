import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

/-- Pointwise version of the variational tail replacement. -/
theorem tail_cost {h x y : ℝ} (hy : 0 < y) (hxy : y < x) (hh : 1 < h*y^2) :
    h*y+1/y < h*x+1/x := by
  have hx := hy.trans hxy
  have hp : 0 < h := pos_of_mul_pos_left (by linarith : 0 < h*y^2) (by positivity)
  have ht : 1 < h*x*y := by nlinarith [mul_pos hp (mul_pos (sub_pos.mpr hxy) hy)]
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr ht)]

theorem derivative_order {B h m q : ℝ} (hb : 0 < B)
    (hp : B ≤ 1-m*q)
    (hh : h*(1-m*q)^2 < 1) (hz : 0 ≤ h) :
    h < 1/B^2 := by
  apply (lt_div_iff₀ (sq_pos_of_pos hb)).mpr
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith) hz) hh

theorem slope_sign {d h : ℝ} (hd : 0 < d)
    (he : h = 2*d) : 0 < h := by linarith

theorem curve_contact {x y b : ℝ} (hb : 0 < b)
    (h : ∀ t : ℝ, -b ≤ t → 0 ≤ t*x) (hy : 0 ≤ y) :
    x = 0 ∧ x-y ≤ 0 := by
  have hp := h 1 (by linarith)
  have hn := h (-b) le_rfl
  have hx : x = 0 := by
    by_contra! hz
    have h' : 0 < x := by rcases lt_or_gt_of_ne hz with ht|ht <;> linarith
    exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (by linarith) h')
  exact ⟨hx,by linarith⟩

theorem endpoint_affine {m p : ℝ}
    (hp : ∀ s : ℝ, 0 ≤ s → s < 1 → p ≤ (1-m*s))
    (h1 : 1-m < p) : False := by
  have h0 := hp 0 le_rfl (by norm_num)
  have hm' : 0 < m := by linarith
  let s := ((1-p)/m+1)/2
  have hsub : 0 ≤ 1-p := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  have hu : s < 1 := by
    unfold s
    linarith [(div_lt_one hm').mpr (show 1-p<m by linarith)]
  have := hp s hs hu
  unfold s at this
  field_simp at this
  nlinarith [mul_neg_of_pos_of_neg hm' (show 1-m-p<0 by linarith)]

end FiveCenters

#print axioms FiveCenters.tail_cost
#print axioms FiveCenters.derivative_order
#print axioms FiveCenters.slope_sign
#print axioms FiveCenters.curve_contact
#print axioms FiveCenters.endpoint_affine
