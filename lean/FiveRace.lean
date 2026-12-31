import FiveLift
import FiveWords
/-! **One-dimensional integrals** for the events that a coordinate leads. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r m : ℕ} {e : Fin (r + 1) → Ev r}

/-- The normal distribution function. -/
def cdf (t : ℝ) : ℝ := ∫ y in Iic t, bell y

/-- The integral of a Hermite polynomial up to a point. -/
def slice : ℕ → ℝ → ℝ
  | 0, t => cdf t
  | n + 1, t => -(herm n t * bell t)

theorem slice_le (n : ℕ) (t : ℝ) : ∫ y, (Iic t).indicator (fun _ => (1:ℝ)) y * herm n y ∂gaussianReal 0 1 = slice n t := by
  have a : ∫ y, (Iic t).indicator (fun _ => (1:ℝ)) y * herm n y ∂gaussianReal 0 1 = ∫ y in Iic t, herm n y * bell y := by
    rw [normal_integral, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Iic t
    · simp only [indicator_of_mem hy, smul_eq_mul]; ring
    · simp only [indicator_of_notMem hy, smul_eq_mul]; ring
  rw [a]
  cases n with
  | zero => simp only [herm_zero, one_mul]; rfl
  | succ n =>
    have i : IntegrableOn (fun y => -(herm (n + 1) y * bell y)) (Iic t) := by
      have := normal_integrable.mp (herm_tempered (n + 1)).int
      refine (this.neg.congr (Eventually.of_forall fun y => ?_)).integrableOn
      simp [mul_comm]
    have k := integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => herm_bell n y) i (herm_tempered n).vanish.2
    rw [integral_neg, sub_zero] at k
    rw [slice]; linarith

theorem slice_lt (n : ℕ) (t : ℝ) : ∫ y, (Iio t).indicator (fun _ => (1:ℝ)) y * herm n y ∂gaussianReal 0 1 = slice n t := by
  rw [← slice_le]
  have na : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine integral_congr_ae ?_
  have : ∀ᵐ y ∂gaussianReal 0 1, y ≠ t := by rw [ae_iff]; simp
  filter_upwards [this] with y hy
  congr 1
  by_cases h : y < t
  · rw [indicator_of_mem (show y ∈ Iio t from h), indicator_of_mem (show y ∈ Iic t from h.le)]
  · rw [indicator_of_notMem (show y ∉ Iio t from h), indicator_of_notMem (show y ∉ Iic t from fun k => h (lt_of_le_of_ne k hy))]

/-- The condition on one of the other coordinates. -/
def behind (j : Fin (r + 1)) (q : Fin r) (t : ℝ) : Set ℝ := if j.succAbove q < j then Iio t else Iic t

theorem behind_slice (j : Fin (r + 1)) (q : Fin r) (n : ℕ) (t : ℝ) : ∫ y, (behind j q t).indicator (fun _ => (1:ℝ)) y * herm n y ∂gaussianReal 0 1 = slice n t := by
  unfold behind; split_ifs
  · exact slice_lt n t
  · exact slice_le n t

theorem lead_insert (j : Fin (r + 1)) (t : ℝ) (y : Fin r → ℝ) : Lead (j.insertNth (α := fun _ => ℝ) t y) j ↔ ∀ q, y q ∈ behind j q t := by
  constructor
  · intro h q
    unfold behind; split_ifs with c
    · have := h.2 _ c; simpa using this
    · have := h.1 (j.succAbove q); simpa using this
  · intro h
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨q, rfl⟩
      · exact le_rfl
      · have := h q
        unfold behind at this; split_ifs at this
        · simpa using (show y q < t from this).le
        · simpa using this
    · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨q, rfl⟩
      · exact absurd hi (lt_irrefl _)
      · have := h q
        rw [behind, if_pos hi] at this
        simpa using this

theorem ahead_insert (j : Fin (r + 1)) (t : ℝ) (y : Fin r → ℝ) : ahead j (j.insertNth (α := fun _ => ℝ) t y) = ∏ q, (behind j q t).indicator (fun _ => (1:ℝ)) (y q) := by
  unfold ahead
  by_cases h : Lead (j.insertNth (α := fun _ => ℝ) t y) j
  · rw [indicator_of_mem (s := {x : Fin (r + 1) → ℝ | Lead x j}) h]
    exact (Finset.prod_eq_one fun q _ => indicator_of_mem ((lead_insert j t y).mp h q) _).symm
  · rw [indicator_of_notMem (s := {x : Fin (r + 1) → ℝ | Lead x j}) h]
    have : ∃ q, y q ∉ behind j q t := by
      by_contra k; push Not at k; exact h ((lead_insert j t y).mpr k)
    obtain ⟨q, hq⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ q) (indicator_of_notMem hq _)).symm

/-- The moments as one-dimensional integrals. -/
theorem portion_line (j : Fin (r + 1)) (l : Fin (r + 1) → ℕ) : portion j l = ∫ t, herm (l j) t * ∏ q : Fin r, slice (l (j.succAbove q)) t ∂gaussianReal 0 1 := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => gaussianReal 0 1) j).symm
  have ii := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (word_slow l (ahead_slow j))
  have a := mp.integral_comp' (fun x : Fin (r + 1) → ℝ => ahead j x * ∏ i, herm (l i) (x i))
  rw [portion, gauss, ← a]
  refine (integral_prod _ ii).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have b (y : Fin r → ℝ) : (fun x : Fin (r + 1) → ℝ => ahead j x * ∏ i, herm (l i) (x i)) ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm (t, y)) = herm (l j) t * ∏ q : Fin r, ((behind j q t).indicator (fun _ => (1:ℝ)) (y q) * herm (l (j.succAbove q)) (y q)) := by
    change ahead j ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm (t, y)) * ∏ i, herm (l i) ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm (t, y) i) = _
    have c : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm (t, y) = j.insertNth (α := fun _ => ℝ) t y := rfl
    rw [c, ahead_insert, Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [Finset.prod_mul_distrib]; ring
  refine (integral_congr_ae (Eventually.of_forall b)).trans ?_
  rw [integral_const_mul]
  have d := integral_fintype_prod_eq_prod (μ := fun _ : Fin r => gaussianReal 0 1) (𝕜 := ℝ) fun q x => (behind j q t).indicator (fun _ => (1:ℝ)) x * herm (l (j.succAbove q)) x
  rw [d]
  simp only [behind_slice]

/-- The integrand in terms of the special count and the other positive counts. -/
def tone (r a : ℕ) (S : Multiset ℕ) (t : ℝ) : ℝ := herm a t * (cdf t ^ (r - Multiset.card S) * (S.map fun n => slice n t).prod)

theorem slice_prod (l : Fin r → ℕ) (t : ℝ) : ∏ q, slice (l q) t = cdf t ^ (r - Multiset.card (nz l)) * ((nz l).map fun n => slice n t).prod := by
  have b : nz l = (Finset.univ.filter fun i => 0 < l i).val.map l := by
    rw [nz, Multiset.filter_map, Finset.filter_val]; rfl
  have c : Multiset.card (nz l) = (Finset.univ.filter fun i => 0 < l i).card := by rw [b, Multiset.card_map]; rfl
  have d : (Finset.univ.filter fun i => ¬0 < l i).card = r - Multiset.card (nz l) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (fun i => 0 < l i)
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [c]; omega
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => 0 < l i), mul_comm, ← d]
  congr 1
  · rw [Finset.prod_congr rfl fun i hi => show slice (l i) t = cdf t by rw [show l i = 0 by have := (Finset.mem_filter.mp hi).2; omega]; rfl, Finset.prod_const]
  · rw [b, Multiset.map_map]; rfl

/-- The square of the one-dimensional integral. -/
def pace (r a : ℕ) (S : Multiset ℕ) : ℝ := (∫ t, tone r a S t ∂gaussianReal 0 1) ^ 2

/-- **The coefficients of the gradient** as finite sums of squares of one-dimensional integrals. -/
theorem clues_tour (h : Simplex r e) (m : ℕ) : clues e (m + 1) = (r + 1 : ℝ) ^ 2 / r * (((m + 1).factorial : ℝ)⁻¹ * tour r (fun a S => pace r a S) (m + 1) 0 []) := by
  rw [clues_portion h, Finset.sum_comm]
  have a (j : Fin (r + 1)) : ∑ I : Fin (m + 1) → Fin (r + 1), portion j (freq I) ^ 2 = tour r (fun a S => pace r a S) (m + 1) 0 [] := by
    rw [← tour_total (pace r) j]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [portion_line, pace]
    simp only [tone, slice_prod fun q => freq I (j.succAbove q)]
  simp only [a]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring
end GaussianCenters
#print axioms GaussianCenters.clues_tour
