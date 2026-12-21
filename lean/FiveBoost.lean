import FiveBase

open Finset Real
noncomputable section
namespace FiveCenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def advance (v z : ℕ → E) (p : ℕ) (c g : ℝ) (j : ℕ) :=
  if j < p then z j + (c*g) • v j else z j

def surcharge (v z : ℕ → E) (p : ℕ) (c g : ℝ) (x : E) :=
  (c^2+c)*g^2*gramSum v p x + c*gramSum z p x

theorem gram_extra (v z x : E) {c g : ℝ} (hc : 0 ≤ c) :
    gram (z + (c*g) • v) x ≤
      gram z x + ((c^2+c)*g^2*gram v x + c*gram z x) := by
  simp only [gram, inner_add_left, real_inner_smul_left]
  linarith only [mul_nonneg hc (sq_nonneg (inner ℝ z x - g*inner ℝ v x))]

theorem surcharge_nonneg (v z : ℕ → E) (p : ℕ) {c g : ℝ} (hc : 0 ≤ c) (x : E) :
    0 ≤ surcharge v z p c g x := by
  have hv : 0 ≤ gramSum v p x := sum_nonneg fun _ _ => gram_nonneg _ _
  have hz : 0 ≤ gramSum z p x := sum_nonneg fun _ _ => gram_nonneg _ _
  unfold surcharge
  positivity

theorem advance_bound (v z : ℕ → E) (p m : ℕ) {c g : ℝ} (hc : 0 ≤ c) (x : E) :
    gramSum (advance v z p c g) m x ≤ gramSum z m x + surcharge v z p c g x := by
  have aux (n : ℕ) : gramSum (advance v z p c g) n x ≤
      gramSum z n x + surcharge v z (min n p) c g x := by
    induction n with
    | zero => simp [surcharge, gramSum]
    | succ n ih =>
      rw [prefix_step, prefix_step z]
      by_cases hn : n < p
      · rw [min_eq_left hn.le] at ih
        rw [min_eq_left (Nat.succ_le_of_lt hn)]
        simp only [advance, if_pos hn, surcharge, prefix_step] at ih ⊢
        linarith only [ih, gram_extra (v n) (z n) x (g := g) hc]
      · have hp := le_of_not_gt hn
        rw [min_eq_right hp] at ih
        rw [min_eq_right (hp.trans (Nat.le_succ n))]
        simp only [advance, if_neg hn] at ih ⊢
        linarith only [ih]
  have mono (y : ℕ → E) : gramSum y (min m p) x ≤ gramSum y p x :=
    sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right _ _)) fun _ _ _ => gram_nonneg _ _
  exact (aux m).trans (add_le_add_right (add_le_add
    (mul_le_mul_of_nonneg_left (mono v) (by positivity))
    (mul_le_mul_of_nonneg_left (mono z) hc)) _)

theorem advance_fits {m : ℕ} {C : ℕ → E → ℝ} {L : E → ℝ} (v : ℕ → E)
    {z : ℕ → E} (old : fits z m C L) (p : ℕ) {c g : ℝ} (hc : 0 ≤ c) :
    fits (advance v z p c g) m C (fun x => L x + surcharge v z p c g x) := by
  intro j hj x
  linarith only [advance_bound v z p (j+1) (g := g) hc x, old j hj x]

theorem advance_score (v z : ℕ → E) (p m : ℕ) (c g : ℝ) :
    score v (advance v z p c g) m = score v z m + c*g*mass v (min m p) := by
  induction m with
  | zero => simp [score, mass]
  | succ m ih =>
    unfold score at ih ⊢
    rw [sum_range_succ, sum_range_succ (fun i => inner ℝ (v i) (z i))]
    by_cases hm : m < p
    · rw [min_eq_left hm.le] at ih
      rw [min_eq_left (Nat.succ_le_of_lt hm)]
      simp only [mass, sum_range_succ, advance, if_pos hm,
        inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at ih ⊢
      linarith
    · have hp := le_of_not_gt hm
      rw [min_eq_right hp] at ih
      rw [min_eq_right (hp.trans (Nat.le_succ m))]
      simp only [advance, if_neg hm] at ih ⊢
      linarith

end FiveCenters

#print axioms FiveCenters.gram_extra
#print axioms FiveCenters.surcharge_nonneg
#print axioms FiveCenters.advance_bound
#print axioms FiveCenters.advance_fits
#print axioms FiveCenters.advance_score
