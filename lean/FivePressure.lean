import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

theorem pin_pressure {f f₀ r l cost W V err β : ℝ} (hβ : 0 < β)
    (eq : f = f₀) (pin : f-r*l ≤ β*W - cost)
    (radial : β*V - cost - err ≤ f₀-r*l) :
    V - err/β ≤ W := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hβ]
  linarith

theorem diagonal_normalization {s r x cost scale : ℝ} (hs : s^2 = r)
    (h : x ≤ cost + scale/2) (h0 : 0 ≤ s) :
    s*x ≤ s*cost+s*scale/2 ∧ s*(s*scale)=r*scale := by
  constructor
  · linarith [mul_le_mul_of_nonneg_left h h0]
  · linear_combination scale*hs

theorem pressure_limit {P W : ℝ} (h : ∀ ε : ℝ, 0 < ε → P - ε ≤ W) :
    P ≤ W := by
  by_contra! hn
  linarith [h ((P-W)/2) (by linarith)]

theorem orbit_trace {k r diagonal off : ℝ} (hr : 0 < r)
    (hk : k = r + 1) (hz : diagonal + r*off = 0)
    (ht : k*diagonal = r) : diagonal-off = 1 := by
  apply (mul_left_cancel₀ hr.ne' : r*(diagonal-off)=r*1 → _)
  linear_combination ht - hz - diagonal*hk

end FiveCenters

#print axioms FiveCenters.pin_pressure
#print axioms FiveCenters.diagonal_normalization
#print axioms FiveCenters.pressure_limit
#print axioms FiveCenters.orbit_trace
