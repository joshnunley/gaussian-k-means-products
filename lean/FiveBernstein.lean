import FiveContact

open Finset Real
noncomputable section
namespace FiveCenters

/-- Bernstein evaluation on the unit interval. -/
def bern (n : ℕ) (b : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ range (n+1), b i * n.choose i * t^i * (1-t)^(n-i)

theorem bern_lower (n : ℕ) (b : ℕ → ℝ) {t c : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 1) (hb : ∀ i ≤ n, c ≤ b i) :
    c ≤ bern n b t := by
  have hw : 0 ≤ 1-t := by linarith
  calc
    c = c*(t+(1-t))^n := by ring_nf
    _ = ∑ i ∈ range (n+1), c * (t^i * (1-t)^(n-i) * n.choose i) := by
      rw [add_pow, mul_sum]
    _ ≤ bern n b t := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ b i * (t^i * (1-t)^(n-i) * n.choose i) :=
          mul_le_mul_of_nonneg_right (hb i (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
        _ = _ := by ring

theorem cell_positive {L R q c y : ℝ} (n : ℕ) (b : ℕ → ℝ) (hc : 0 < c)
    (h : L < R) (hl : L ≤ q) (hr : q ≤ R)
    (hb : ∀ i ≤ n, c ≤ b i)
    (he : y = bern n b ((q-L)/(R-L))) : 0 < y := by
  have hd := sub_pos.mpr h
  rw [he]
  exact hc.trans_le (bern_lower n b (div_nonneg (sub_nonneg.mpr hl) hd.le)
    ((div_le_iff₀ hd).mpr (by linarith)) hb)

def lowTerms (l a b c d q : ℝ) :=
  l+(l-1)*a*q+(l-2)*b*q^2+(l-3)*c*q^3+(l-4)*d*q^4

def geoPoly (l a b c d q : ℝ) :=
  let B₁ := (l-1)*a
  let B₂ := (l-2)*b
  let B₃ := (l-3)*c
  let B₄ := (l-4)*d
  (2*a*B₁-B₂-a^2*l)+(2*a*B₂-B₃-a^2*B₁)*q+
    (2*a*B₃-B₄-a^2*B₂)*q^2+(2*a*B₄-a^2*B₃)*q^3-a^2*B₄*q^4

theorem clear_geometric (l a b c d q : ℝ) (hd : 0 < 1-a*q) :
    (1-a*q)^2 * obstacle l (lowTerms l a b c d q) (1/(1-a*q)) =
    q^2 * geoPoly l a b c d q := by
  unfold obstacle lowTerms geoPoly
  dsimp
  field_simp
  ring

theorem geometric_test {l a b c d q : ℝ} (hq : 0 < q) (hd : 0 < 1-a*q)
    (hp : 0 < geoPoly l a b c d q) :
    0 < obstacle l (lowTerms l a b c d q) (1/(1-a*q)) := by
  apply pos_of_mul_pos_right _ (sq_nonneg (1-a*q))
  rw [clear_geometric _ _ _ _ _ _ hd]
  exact mul_pos (sq_pos_of_pos hq) hp

def partialA (a b c d q : ℝ) := 1 + a*q + b*q^2 + c*q^3 + d*q^4

theorem alternative_test (a b c d q : ℝ) :
    obstacle 4 (lowTerms 4 a b c d q) (partialA a b c d q) =
    1+2*a*q+3*b*q^2+4*c*q^3+5*d*q^4-(partialA a b c d q)^2 := by
  unfold obstacle lowTerms partialA
  ring

theorem top_test {l B B₁ x : ℝ} (hm : B ≤ B₁) (hp : 0 < obstacle l B₁ x) :
    0 < obstacle l B x := by
  unfold obstacle at *
  linarith

end FiveCenters

#print axioms FiveCenters.bern_lower
#print axioms FiveCenters.cell_positive
#print axioms FiveCenters.clear_geometric
#print axioms FiveCenters.geometric_test
#print axioms FiveCenters.alternative_test
#print axioms FiveCenters.top_test
