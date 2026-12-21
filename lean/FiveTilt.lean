import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

variable {ι : Type*} [Fintype ι]

/-- Pairwise certificate for an increasing change of density. -/
theorem tilt_sum (p f g : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i j, 0 ≤ (f i-f j)*(g i-g j)) :
    (∑ i, p i * f i)*(∑ i, p i * g i) ≤
    (∑ i, p i)*(∑ i, p i * (f i * g i)) := by
  have aux : 0 ≤ ∑ i, ∑ j, p i*p j*((f i-f j)*(g i-g j)) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hp j)) (h i j)
  have he (i j : ι) :
      p i*p j*((f i-f j)*(g i-g j)) =
      p i*(f i*g i)*p j + p i*(p j*(f j*g j))
      - (p i*f i)*(p j*g j) - (p i*g i)*(p j*f j) := by ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at aux
  linarith

theorem ratio_step {R R' M W : ℝ} (hw : 0 < W)
    (cov : R*W ≤ M) (h : R'*W=M) : R ≤ R' := by
  apply le_of_mul_le_mul_right _ hw
  exact cov.trans h.ge

theorem ratio_propagate (R : ℕ → ℝ) (h : 1426/1000 < R 18)
    (step : ∀ k, 18 ≤ k → R k ≤ R (k+1)) {k : ℕ} (hk : 18 ≤ k) :
    1426/1000 < R k := by
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact ih.trans_le (step n hn)

theorem tensor_norm {k : ℝ} (hk : 0 < k) :
    k * ((k-1)/k)^3 + k*(k-1)*(-1/k)^3 = (k-1)*(k-2)/k := by
  field_simp
  ring

theorem moment_ratio {k p q b r : ℝ} (hp : 0 < p) (hb : 0 < b)
    (h1 : b=k*(k-1)*p) (h2 : 2*r*b=k*(k-1)*(k-2)*q) :
    r=(k-2)*q/(2*p) := by
  rw [eq_div_iff (by positivity : (2:ℝ)*p ≠ 0)]
  apply mul_left_cancel₀ hb.ne'
  linear_combination p*h2-((k-2)*q)*h1

theorem third_coefficient {k b r χ γ N h : ℝ}
    (hk : 2 < k) (hb : 0 < b) (hg : γ=(k-1)/k)
    (hn : N=(k-1)*(k-2)/k) (hh : h=k*b^2/(k-1)^2)
    (ht : 6*χ*γ*N=(r*b)^2) : 3*χ/h=k*r^2/(2*(k-2)) := by
  have hk' : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hk2 : 0 < k-2 := by linarith
  rw [hg,hn] at ht
  rw [hh]
  field_simp at ht ⊢
  nlinarith

end FiveCenters

#print axioms FiveCenters.tilt_sum
#print axioms FiveCenters.ratio_step
#print axioms FiveCenters.ratio_propagate
#print axioms FiveCenters.tensor_norm
#print axioms FiveCenters.moment_ratio
#print axioms FiveCenters.third_coefficient
