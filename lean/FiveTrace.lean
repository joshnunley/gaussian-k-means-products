import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem filter_product (A : Finset ι) (p : ι → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, 0 ≤ p i ∧ p i ≤ t) :
    ∏ i ∈ A, p i ≤ t ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (h a).2 ih (prod_nonneg (fun i _ => (h i).1)) ht

/-- Squared Hermite tensor weights indexed by first eigen-coordinate and the other slots. -/
theorem degree_trace {κ : Type*} [Fintype κ] (w b : ι → κ → ℝ)
    (p : ι → ℝ) {t c r : ℝ} (j : ℕ) (hr : 0 < r) (hp : ∀ i, 0 ≤ p i)
    (hw : ∀ i a, 0 ≤ w i a) (hm : ∀ i, ∑ a, w i a = c/r)
    (hb : ∀ i a, b i a ≤ t^j) (hs : ∑ i, p i=t) :
    (∑ i, ∑ a, w i a*p i*b i a) ≤ c*t^(j+1)/r := by
  calc
    _ ≤ ∑ i, ∑ a, w i a*p i*t^j := by
      exact sum_le_sum (fun i _ => sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (hb i a) (mul_nonneg (hw i a) (hp i))))
    _ = _ := by
      simp only [← sum_mul, hm, ← mul_sum, hs]
      field_simp
      ring

theorem sum_trace {W B : ℕ → ℝ} {C K r : ℝ}
    (hW : HasSum W C) (hB : HasSum B K) (hb : ∀ j, W j ≤ B j/r) :
    C ≤ K/r := by
  simp only [div_eq_mul_inv] at hb ⊢
  exact hasSum_le hb hW (hB.mul_right _)

theorem gain_parameter {r a P d : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hd : d = √r * P/2)
    (ht : P < 1/√(a^2/r)) :
    2*d*(a/r) < 1 := by
  have hs := Real.sqrt_pos_of_pos hr
  rw [Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le] at ht
  rw [hd]
  field_simp at ht ⊢
  nlinarith [mul_lt_mul_of_pos_left ht hs, Real.sq_sqrt hr.le]

end FiveCenters

#print axioms FiveCenters.filter_product
#print axioms FiveCenters.degree_trace
#print axioms FiveCenters.sum_trace
#print axioms FiveCenters.gain_parameter
