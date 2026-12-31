import FiveStein
/-! **Sums over words by type**: a symmetric function of the letter counts is summed by a recursion on the multiset of positive counts. -/
open Finset
noncomputable section
namespace GaussianCenters
variable {k m : ℕ}

/-- The multiset of positive values. -/
def nz (l : Fin k → ℕ) : Multiset ℕ := (Finset.univ.val.map l).filter (0 < ·)

/-- One more letter. -/
def bump (l : Fin k → ℕ) (i : Fin k) : Fin k → ℕ := fun j => (if i = j then 1 else 0) + l j

theorem univ_split (i : Fin k) : (Finset.univ : Finset (Fin k)).val = i ::ₘ (Finset.univ.erase i).val := by
  rw [Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val i)]

theorem nz_split (l : Fin k → ℕ) (i : Fin k) : nz l = Multiset.filter (0 < ·) (l i ::ₘ ((Finset.univ.erase i).val.map l)) := by
  rw [nz, univ_split i, Multiset.map_cons]

theorem nz_bump (l : Fin k → ℕ) (i : Fin k) : nz (bump l i) = Multiset.filter (0 < ·) ((l i + 1) ::ₘ ((Finset.univ.erase i).val.map l)) := by
  rw [nz, univ_split i, Multiset.map_cons]
  congr 2
  · simp [bump, add_comm]
  · refine Multiset.map_congr rfl fun j hj => ?_
    have : i ≠ j := fun e => by subst e; exact absurd (Finset.mem_val.mp hj) (Finset.notMem_erase _ _)
    simp [bump, this]

theorem nz_bump_zero {l : Fin k → ℕ} {i : Fin k} (h : l i = 0) : nz (bump l i) = 1 ::ₘ nz l := by
  rw [nz_bump, nz_split l i, h, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_neg _ (by omega)]

theorem nz_bump_pos {l : Fin k → ℕ} {i : Fin k} (h : 0 < l i) : nz (bump l i) = (l i + 1) ::ₘ (nz l).erase (l i) := by
  rw [nz_bump, nz_split l i, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_pos _ h, Multiset.erase_cons_head]

/-- **One letter by type.** -/
theorem letter_sum (H : Multiset ℕ → ℝ) (l : Fin k → ℕ) : ∑ i, H (nz (bump l i)) = ((nz l).map fun n => H ((n + 1) ::ₘ (nz l).erase n)).sum + ((k:ℝ) - Multiset.card (nz l)) * H (1 ::ₘ nz l) := by
  classical
  have a : ∑ i, H (nz (bump l i)) = ∑ i ∈ Finset.univ.filter (fun i => 0 < l i), H ((l i + 1) ::ₘ (nz l).erase (l i)) + ∑ i ∈ Finset.univ.filter (fun i => ¬0 < l i), H (1 ::ₘ nz l) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => 0 < l i)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by rw [nz_bump_pos (Finset.mem_filter.mp hi).2]
    · exact Finset.sum_congr rfl fun i hi => by rw [nz_bump_zero (by have := (Finset.mem_filter.mp hi).2; omega)]
  have b : nz l = (Finset.univ.filter fun i => 0 < l i).val.map l := by
    rw [nz, Multiset.filter_map, Finset.filter_val]; rfl
  have c : Multiset.card (nz l) = (Finset.univ.filter fun i => 0 < l i).card := by rw [b, Multiset.card_map]; rfl
  have d : ((Finset.univ.filter fun i => ¬0 < l i).card : ℝ) = (k:ℝ) - Multiset.card (nz l) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (fun i => 0 < l i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [c, eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
  rw [a, Finset.sum_const, nsmul_eq_mul, d]
  congr 1
  conv_rhs => rw [show ((nz l).map fun n => H ((n + 1) ::ₘ (nz l).erase n)) = ((Finset.univ.filter fun i => 0 < l i).val.map l).map (fun n => H ((n + 1) ::ₘ (nz l).erase n)) by rw [← b]]
  rw [Multiset.map_map]; rfl

theorem freq_bump (I : Fin m → Fin k) (l : Fin k → ℕ) (i : Fin k) : (fun j => l j + freq (Fin.cons i I : Fin (m + 1) → Fin k) j) = fun j => bump l i j + freq I j := by
  funext j; rw [freq_cons, bump]; ring

/-- Insertion in decreasing order. -/
def place : ℕ → List ℕ → List ℕ := List.orderedInsert (· ≥ ·)

theorem place_coe (n : ℕ) (L : List ℕ) : ((place n L : List ℕ) : Multiset ℕ) = n ::ₘ (L : Multiset ℕ) := Multiset.coe_eq_coe.mpr (List.perm_orderedInsert _ n L)

/-- The recursion with one special coordinate, on multisets. -/
def trip (r : ℕ) (H : ℕ → Multiset ℕ → ℝ) : ℕ → ℕ → Multiset ℕ → ℝ
  | 0, a, S => H a S
  | m + 1, a, S => trip r H m (a + 1) S + ((S.map fun n => trip r H m a ((n + 1) ::ₘ S.erase n)).sum + ((r:ℝ) - Multiset.card S) * trip r H m a (1 ::ₘ S))

/-- **Sums over words with a special coordinate.** -/
theorem trip_sum {r : ℕ} (H : ℕ → Multiset ℕ → ℝ) (j : Fin (r + 1)) : ∀ (m : ℕ) (l : Fin (r + 1) → ℕ),
    ∑ I : Fin m → Fin (r + 1), H (l j + freq I j) (nz fun i => l (j.succAbove i) + freq I (j.succAbove i)) = trip r H m (l j) (nz fun i => l (j.succAbove i))
  | 0, l => by
    rw [Fintype.sum_unique]
    simp [trip, freq]
  | m + 1, l => by
    have st : ∀ i, ∑ I : Fin m → Fin (r + 1), H (l j + freq (Fin.cons i I : Fin (m + 1) → Fin (r + 1)) j) (nz fun q => l (j.succAbove q) + freq (Fin.cons i I : Fin (m + 1) → Fin (r + 1)) (j.succAbove q)) =
        trip r H m (bump l i j) (nz fun q => bump l i (j.succAbove q)) := fun i => by
      rw [← trip_sum H j m (bump l i)]
      refine Finset.sum_congr rfl fun I _ => ?_
      have e := freq_bump I l i
      rw [show l j + freq (Fin.cons i I : Fin (m + 1) → Fin (r + 1)) j = bump l i j + freq I j from congrFun e j]
      exact congrArg (fun q : Fin r → ℕ => H (bump l i j + freq I j) (nz q)) (funext fun q => congrFun e (j.succAbove q))
    rw [← (Fin.consEquiv fun _ => Fin (r + 1)).sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun i _ => st i).trans ?_
    rw [Fin.sum_univ_succAbove _ j, trip]
    congr 1
    · have b : (fun q => bump l j (j.succAbove q)) = fun q => l (j.succAbove q) := funext fun q => by simp [bump, (Fin.succAbove_ne j q).symm]
      have c : bump l j j = l j + 1 := by simp [bump, add_comm]
      rw [b, c]
    · have b (i : Fin r) : (fun q => bump l (j.succAbove i) (j.succAbove q)) = bump (fun q => l (j.succAbove q)) i := funext fun q => by simp [bump]
      have c (i : Fin r) : bump l (j.succAbove i) j = l j := by simp [bump, Fin.succAbove_ne j i]
      simp only [b, c]
      exact letter_sum (trip r H m (l j)) fun q => l (j.succAbove q)

/-- The recursion on ordered lists. -/
def tour (r : ℕ) (H : ℕ → List ℕ → ℝ) : ℕ → ℕ → List ℕ → ℝ
  | 0, a, S => H a S
  | m + 1, a, S => tour r H m (a + 1) S + ((S.map fun n => tour r H m a (place (n + 1) (S.erase n))).sum + ((r:ℝ) - S.length) * tour r H m a (place 1 S))

theorem trip_tour (r : ℕ) (H : ℕ → Multiset ℕ → ℝ) : ∀ (m a : ℕ) (S : List ℕ), trip r H m a S = tour r (fun a S => H a S) m a S
  | 0, a, S => rfl
  | m + 1, a, S => by
    rw [trip, tour, ← trip_tour r H m (a + 1) S, ← trip_tour r H m a (place 1 S), place_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.coe_card]
    congr 3
    refine List.map_congr_left fun n _ => ?_
    rw [← trip_tour r H m a, place_coe, Multiset.coe_erase]

theorem tour_total {r : ℕ} (H : ℕ → Multiset ℕ → ℝ) (j : Fin (r + 1)) (m : ℕ) : ∑ I : Fin m → Fin (r + 1), H (freq I j) (nz fun i => freq I (j.succAbove i)) = tour r (fun a S => H a S) m 0 [] := by
  have := trip_sum H j m (fun _ => 0)
  simp only [zero_add] at this
  rw [this, ← trip_tour]
  congr 1
  rw [nz, Multiset.coe_nil, Multiset.filter_eq_nil]
  intro a ha
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp ha
  exact lt_irrefl _
end GaussianCenters
#print axioms GaussianCenters.tour_total
