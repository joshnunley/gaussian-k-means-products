import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

/-- The lower inequality for q A'(q) from retaining all terms below degree L. -/
def obstacle (L B x : ℝ) := (L+1)*x-x^2-B

theorem chord_obstacle {L B x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (pa : 0 < obstacle L B a) (pb : 0 < obstacle L B b) : 0 < obstacle L B x := by
  rcases ha.eq_or_lt with h|h
  · rwa [← h]
  have hm : 0 < (b-a)*obstacle L B x := by
    have h1 := mul_nonneg (sub_nonneg.mpr hb) pa.le
    have h2 := mul_pos (sub_pos.mpr h) pb
    have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha))
      (sub_nonneg.mpr (ha.trans hb))
    unfold obstacle at *
    linarith
  exact pos_of_mul_pos_right hm (sub_nonneg.mpr (ha.trans hb))

theorem first_zero {u v A D : ℝ} (hv : 0 < v) (hu : 0 < u)
    (hA : A*v=1)
    (hD : (A+D)*u ≤ u/v^2) : D ≤ A*(A-1) := by
  have he : A = 1/v := (eq_div_iff hv.ne').mpr hA
  have hs : (A+D)*u ≤ A^2*u := by
    rw [he] at hD ⊢
    convert hD using 1
    field_simp
  have h := le_of_mul_le_mul_right hs hu
  nlinarith

theorem no_contact {L B A D lo hi : ℝ} (ha : lo ≤ A) (hb : A ≤ hi)
    (pa : 0 < obstacle L B lo) (pb : 0 < obstacle L B hi)
    (ht : L*A-B ≤ D) (hs : D ≤ A*(A-1)) : False := by
  have h := chord_obstacle ha hb pa pb
  unfold obstacle at h
  nlinarith

theorem obstacle_tail {L B A D : ℝ} (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (h : D - (L*A-B) = ∑ i ∈ range n, (i:ℝ)*a i) :
    L*A-B ≤ D := by
  have aux : 0 ≤ ∑ i ∈ range n, (i:ℝ)*a i := by
    exact sum_nonneg fun i _ => mul_nonneg (by positivity) (ha i)
  linarith

theorem tangent_bound {h m α : ℝ} (hm : m < 1)
    (ha : α ≤ m) (ht : h/(1-m) ≤ 1) : h+α ≤ 1 := by
  have := (div_le_iff₀ (sub_pos.mpr hm)).mp ht
  linarith

theorem initial_comparison {m α q : ℝ} (ha : α ≤ m) (hq : 0 ≤ q)
    (hu : 0 < 1-m*q) :
    0 < 1-α*q ∧ 1/(1-α*q) ≤ 1/(1-m*q) := by
  have h : 1-m*q ≤ 1-α*q := by nlinarith
  exact ⟨hu.trans_le h, one_div_le_one_div_of_le hu h⟩

theorem large_obstruction {h α : ℝ} (he : h+α ≤ 1) (hd : 1021/1000 < h+α) :
    False := by linarith

theorem ratio_obstruction {h α k R : ℝ} (hh : 0 ≤ h) (hk : 18 ≤ k)
    (hr : 1426/1000 < R) (he : 2*(k-2)*α=k*R^2) : 1 < h+α := by
  have hl : 2 < R^2 := by nlinarith
  have hu := mul_lt_mul_of_pos_left hl (show 0 < k by linarith)
  have ha : 1 < α := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(k-2) by linarith)
    linarith
  linarith

theorem initial_defect {α a₂ q : ℝ} (ha : a₂ < α^2) (hq : 0 < q) :
    1+2*α*q+3*a₂*q^2 < 1+2*α*q+3*α^2*q^2 := by
  linarith [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hq)]

end FiveCenters

#print axioms FiveCenters.chord_obstacle
#print axioms FiveCenters.first_zero
#print axioms FiveCenters.no_contact
#print axioms FiveCenters.obstacle_tail
#print axioms FiveCenters.tangent_bound
#print axioms FiveCenters.initial_comparison
#print axioms FiveCenters.large_obstruction
#print axioms FiveCenters.ratio_obstruction
#print axioms FiveCenters.initial_defect
