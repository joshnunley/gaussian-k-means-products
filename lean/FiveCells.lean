import FiveBernstein
import FiveSeries

open Finset Real
noncomputable section
namespace FiveCenters

/-- The exact interface to a lower polynomial in a Bernstein certificate. -/
def enclosed (L R c : ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ b : ℕ → ℝ, (∀ i ≤ n, c ≤ b i) ∧
    ∀ q ∈ Set.Icc L R, bern n b ((q-L)/(R-L)) ≤ f q

theorem positive_on_cell {L R c q : ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hc : 0 < c) (hr : L < R) (hq : q ∈ Set.Icc L R) (h : enclosed L R c n f) :
    0 < f q := by
  obtain ⟨b,hb,he⟩ := h
  exact lt_of_lt_of_le (cell_positive n b hc hr hq.1 hq.2 hb rfl) (he q hq)

theorem geometric_cell {l a b c d q R : ℝ} {n : ℕ} (hq : 0 < q)
    (hR : q ≤ R) (hd : 0 < 1-a*q)
    (h : enclosed 0 R (5/1000) n (geoPoly l a b c d)) :
    0 < obstacle l (lowTerms l a b c d q) (1/(1-a*q)) :=
  geometric_test hq hd (positive_on_cell (by norm_num) (hq.trans_le hR) ⟨hq.le,hR⟩ h)

theorem alternative_cell {a b c d q : ℝ} (hq : 9/10 ≤ q) (hu : q ≤ 1)
    (h : enclosed (9/10) 1 (59/1000) 8
      (fun t => 1+2*a*t+3*b*t^2+4*c*t^3+5*d*t^4-(partialA a b c d t)^2)) :
    0 < obstacle 4 (lowTerms 4 a b c d q) (partialA a b c d q) := by
  rw [alternative_test]
  exact positive_on_cell (L:=9/10) (R:=1) (c:=59/1000) (q:=q) (by norm_num) (by norm_num) ⟨hq,hu⟩ h

theorem top_cell {l a b c d q x : ℝ} (hl : 4 ≤ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (top : 15/1000 ≤ obstacle l (lowTerms l a b c d 1) x) :
    0 < obstacle l (lowTerms l a b c d q) x := by
  apply top_test _ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 15/1000) top)
  unfold lowTerms
  simp only [one_pow, mul_one]
  have aux (y : ℝ) (hy : 0 ≤ y) (j : ℕ) : y*q^j ≤ y :=
    mul_le_of_le_one_right hy (pow_le_one₀ hq hu)
  have h1 : 0 ≤ l-1 := by linarith
  have h2 : 0 ≤ l-2 := by linarith
  have h3 : 0 ≤ l-3 := by linarith
  have h4 : 0 ≤ l-4 := by linarith
  have h := aux ((l-1)*a) (by positivity) 1
  rw [pow_one] at h
  linarith only [h,aux ((l-2)*b) (by positivity) 2,
     aux ((l-3)*c) (by positivity) 3,aux ((l-4)*d) (by positivity) 4]

theorem first_contact_impossible {l : ℕ} {q a b c d A D x : ℝ} {w : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hA : HasSum w A) (hD : HasSum (fun i : ℕ => (i:ℝ)*w i) D)
    (hB : (∑ i ∈ range l, ((l:ℝ)-i)*w i) = lowTerms l a b c d q)
    (hl : 4 ≤ (l:ℝ)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hq : 0 < q) (hu : q ≤ 1) (hx : A ≤ x)
    (top : 15/1000 ≤ obstacle l (lowTerms l a b c d 1) x)
    (hden : 0 < 1-a*q) (hge : 1/(1-a*q) ≤ A)
    (halt : partialA a b c d q ≤ A)
    (cells : (∃ n, enclosed 0 1 (5/1000) n (geoPoly l a b c d)) ∨
      (l=4 ∧ enclosed 0 (9/10) (5/1000) 3 (geoPoly 4 a b c d) ∧
       enclosed (9/10) 1 (59/1000) 8
        (fun t => 1+2*a*t+3*b*t^2+4*c*t^3+5*d*t^4-(partialA a b c d t)^2)))
    (hs : D ≤ A*(A-1)) : False := by
  have ht := top_cell hl ha hb hc hd hq.le hu top
  have h := low_terms_sum l hw hA hD
  rw [hB] at h
  rcases cells with ⟨n,hc1⟩|⟨rfl,hc2,hc3⟩
  · exact no_contact hge hx (geometric_cell hq hu hden hc1) ht h hs
  · norm_num only [Nat.cast_ofNat] at ht h
    rcases le_total q (9/10) with hq'|hq'
    · exact no_contact hge hx (geometric_cell hq hq' hden hc2) ht h hs
    · exact no_contact halt hx (alternative_cell hq' hu hc3) ht h hs

end FiveCenters

#print axioms FiveCenters.positive_on_cell
#print axioms FiveCenters.geometric_cell
#print axioms FiveCenters.alternative_cell
#print axioms FiveCenters.top_cell
#print axioms FiveCenters.first_contact_impossible
