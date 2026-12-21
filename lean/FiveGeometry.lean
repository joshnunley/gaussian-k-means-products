import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

theorem expected_gain {j a u g : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hj : j = a*(a+u*g) - a^2/2) :
    (j - a^2/2)/(a*u) = g := by
  rw [div_eq_iff (by positivity : a*u ≠ 0)]
  linarith

theorem assign_mean (n : ℕ) (x : ℕ → ℝ) (a m : ℝ)
    (hm : ∑ i ∈ range n, x i = (n:ℝ)*m) :
    (∑ i ∈ range n, (2*x i*a-a^2)) = (n:ℝ)*(m^2 - (a-m)^2) := by
  simp only [sum_sub_distrib, ← sum_mul, ← mul_sum, hm, sum_const, card_range,
    nsmul_eq_mul]
  ring

theorem localization {X A Y B u a δ : ℝ}
    (hu : 0 < u) (ha : 0 < a) (h : A ≤ B)
    (he : (X-A)-(Y-B) ≤ δ*u) : (X-B)/(a*u) ≤ (Y-B)/(a*u)+δ/a := by
  field_simp
  linarith

theorem face_gain {p q k : ℝ} (hk : 1 < k) (h : (k-1)*q = k*p-1) :
    q = (p-1/k)/(1-1/k) := by
  have hp : 0 < k := by linarith
  have hd : 0 < 1-1/k := by
    have h' : 1/k < 1 := (div_lt_iff₀ hp).mpr (by linarith)
    linarith
  rw [eq_div_iff hd.ne']
  field_simp
  linarith

theorem winner_strip {m f t e : ℝ} (ht : 0 < t)
    (h : m*t^2 ≤ e^2) :
    m+f ≤ f+(e/t)^2 := by
  rw [div_pow]
  linarith [(le_div_iff₀ (sq_pos_of_pos ht)).mpr h]

theorem radius_bounds {r a h : ℝ} (hr : 0 < r) (hh : 0 ≤ a)
    (he : r*h=a^2) : √r * √h = a := by
  rw [← Real.sqrt_mul hr.le, he, Real.sqrt_sq hh]

theorem positive_curve {h B : ℝ} (hh : 0 ≤ h) (hb : 0 < B) :
    2*√h ≤ h*B + 1/B := by
  have hl := sq_nonneg (√h * B - 1)
  rw [sub_sq, mul_pow, Real.sq_sqrt hh] at hl
  field_simp
  nlinarith [Real.sq_sqrt hh]

end FiveCenters

#print axioms FiveCenters.expected_gain
#print axioms FiveCenters.assign_mean
#print axioms FiveCenters.localization
#print axioms FiveCenters.face_gain
#print axioms FiveCenters.winner_strip
#print axioms FiveCenters.radius_bounds
#print axioms FiveCenters.positive_curve
