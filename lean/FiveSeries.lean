import FiveContact

open Finset Real
noncomputable section
namespace FiveCenters

/-- Low-degree coefficients, followed by the complete positive series. -/
theorem low_terms_sum {w : ℕ → ℝ} {A D : ℝ} (l : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hA : HasSum w A)
    (hD : HasSum (fun i : ℕ => (i:ℝ)*w i) D) :
    (l:ℝ)*A - (∑ i ∈ range l, ((l:ℝ)-i)*w i) ≤ D := by
  let t : ℕ → ℝ := fun i => ((l:ℝ)-i)*w i
  have ht : HasSum t ((l:ℝ)*A - D) := by
    simp only [t, sub_mul]
    exact (hA.mul_left (l:ℝ)).sub hD
  have hb : HasSum ((↑(range l) : Set ℕ).indicator t)
      (∑ i ∈ range l, t i) := by
    have he : ∑ i ∈ range l, ((↑(range l) : Set ℕ).indicator t) i = ∑ i ∈ range l, t i := by
      exact sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_coe.mpr hi) _
    rw [← he]
    exact hasSum_sum_of_ne_finset_zero (s := range l) (by intro i hi; exact Set.indicator_of_notMem (by simpa only [Finset.mem_coe] using hi) _)
  have hle : (l:ℝ)*A - D ≤ ∑ i ∈ range l, t i := by
    apply hasSum_le _ ht hb
    intro i
    by_cases hi : i ∈ range l
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi)]
    · have h : (l:ℝ) ≤ i := by exact_mod_cast le_of_not_gt (mt mem_range.mpr hi)
      simp only [Set.indicator, Finset.mem_coe, hi, if_false]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hw i)
  unfold t at hle
  linarith

theorem series_obstruction {w : ℕ → ℝ} {A D lo hi : ℝ} (l : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hA : HasSum w A)
    (hD : HasSum (fun i : ℕ => (i:ℝ)*w i) D)
    (ha : lo ≤ A) (hb : A ≤ hi)
    (pa : 0 < obstacle l (∑ i ∈ range l, ((l:ℝ)-i)*w i) lo)
    (pb : 0 < obstacle l (∑ i ∈ range l, ((l:ℝ)-i)*w i) hi)
    (hs : D ≤ A*(A-1)) : False :=
  no_contact ha hb pa pb (low_terms_sum l hw hA hD) hs

theorem endpoint_upper {a : ℕ → ℝ} {q A top : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (he : HasSum (fun i => a i*q^i) A) (ht : HasSum a top) :
    A ≤ top := by
  exact hasSum_le (fun i => mul_le_of_le_one_right (ha i)
    (pow_le_one₀ hq hu)) he ht

end FiveCenters

#print axioms FiveCenters.low_terms_sum
#print axioms FiveCenters.series_obstruction
#print axioms FiveCenters.endpoint_upper
