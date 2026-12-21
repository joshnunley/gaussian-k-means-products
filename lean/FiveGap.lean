import FiveBoost

open Finset Real
noncomputable section
namespace FiveCenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

def charge (e : ι → E) (L : E → ℝ) : ℝ := ∑ i, L (e i)

theorem charge_gram (e : ι → E) (parseval : ∀ v, ∑ i, gram v (e i) = ‖v‖^2)
    (z : ℕ → E) (p : ℕ) : charge e (gramSum z p) = mass z p := by
  unfold charge gramSum mass
  rw [sum_comm]
  simp only [parseval]

theorem charge_extra (e : ι → E) (hp : ∀ v, ∑ i, gram v (e i) = ‖v‖^2)
    (v z : ℕ → E) (p : ℕ) (c g : ℝ) (L : E → ℝ) :
    charge e (fun x => L x + surcharge v z p c g x) =
      charge e L + ((c^2+c)*g^2*mass v p + c*mass z p) := by
  have h := charge_gram e hp
  unfold charge at h ⊢
  simp only [surcharge, sum_add_distrib, ← mul_sum, h]

theorem deficit {s M A L c g t z : ℝ}
    (ha : 0 < A) (hc : 0 < c) (hs : 2*A*(1+c)*g = 1)
    (hz : z ≤ g^2*t + L)
    (hp : s + c*g*t ≤ M + A*(L + ((c^2+c)*g^2*t + c*z))) :
    s ≤ M - A*c^2*g^2*t + A*(1+c)*L := by
  linear_combination hp + A*c*hz + c*g*t*hs

/-- Only the comparison for this modified list and its enlarged Gram budget is needed. -/
theorem uniform_gap (e : ι → E) (parseval : ∀ v, ∑ i, gram v (e i) = ‖v‖^2)
    (v z : ℕ → E) (p m : ℕ) (hpm : p ≤ m)
    (C : ℕ → E → ℝ) (L : E → ℝ) (old : fits z m C L)
    {M A c g : ℝ} (ha : 0 < A) (hc : 0 < c) (hs : 2*A*(1+c)*g = 1)
    (hz : mass z p ≤ g^2*mass v p + charge e L)
    (hL : ∀ x, 0 ≤ L x)
    (compare : (∀ x, 0 ≤ L x + surcharge v z p c g x) →
      fits (advance v z p c g) m C (fun x => L x + surcharge v z p c g x) →
      score v (advance v z p c g) m ≤
        M + A*charge e (fun x => L x + surcharge v z p c g x)) :
    score v z m ≤ M - A*c^2*g^2*mass v p + A*(1+c)*charge e L := by
  have h := compare (fun x => add_nonneg (hL x)
    (surcharge_nonneg v z p (g := g) hc.le x)) (advance_fits v old p hc.le)
  rw [advance_score, min_eq_right hpm, charge_extra e parseval] at h
  exact deficit ha hc hs hz h

theorem choose_boost {A g : ℝ} (ha : 0 < A) (hg : 0 < g) (hs : 2*A*g < 1) :
    ∃ c : ℝ, 0 < c ∧ 2*A*(1+c)*g = 1 := by
  have hp : 0 < 2*A*g := by positivity
  refine ⟨1/(2*A*g)-1, sub_pos.mpr ((lt_div_iff₀ hp).mpr (by linarith)), ?_⟩
  field_simp
  ring

theorem survives_errors {A c g t L s M u : ℝ}
    (hb : s ≤ M-A*c^2*g^2*t+A*(1+c)*L)
    (he : A*(1+c)*L + u < A*c^2*g^2*t/2) :
    s + u < M - A*c^2*g^2*t/2 := by linarith

end FiveCenters

#print axioms FiveCenters.charge_gram
#print axioms FiveCenters.charge_extra
#print axioms FiveCenters.deficit
#print axioms FiveCenters.uniform_gap
#print axioms FiveCenters.choose_boost
#print axioms FiveCenters.survives_errors
