import FiveArcs
import FiveStein
import PursuitGaussTilt
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-! **The trace of the prediction matrix as an integral over a product of cones.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {s : ℝ}

/-- The indicator that vertex `j` is the first best one. -/
def seat (e : Fin (r + 1) → Ev r) (j : Fin (r + 1)) (x : Fin r → ℝ) : ℝ := {x : Ev r | First e j x}.indicator (fun _ => 1) (toLp 2 x)

theorem seat_meas (j) : Measurable (seat e j) := (measurable_const.indicator (first_meas j)).comp (PiLp.continuous_toLp 2 _).measurable
theorem seat_cases (j) (x : Fin r → ℝ) : seat e j x = 0 ∨ seat e j x = 1 := by
  unfold seat; by_cases h : (toLp 2 x : Ev r) ∈ {x : Ev r | First e j x}
  · right; rw [indicator_of_mem h]
  · left; rw [indicator_of_notMem h]
theorem seat_abs (j) (x : Fin r → ℝ) : |seat e j x| ≤ 1 := by rcases seat_cases (e := e) j x with h | h <;> rw [h] <;> simp
theorem seat_sum (x : Fin r → ℝ) : ∑ j, seat e j x = 1 := by
  obtain ⟨i, hi⟩ := first_exists (e := e) (toLp 2 x)
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem (s := {x : Ev r | First e i x}) hi _
  · intro j _ hj; exact indicator_of_notMem (s := {x : Ev r | First e j x}) (fun k => hj (first_unique k hi)) _
  · exact fun k => absurd (Finset.mem_univ i) k

/-- The chance that two correlated vectors have the same best vertex `j`. -/
def match2 (e : Fin (r + 1) → Ev r) (s : ℝ) (j k : Fin (r + 1)) : ℝ := ∫ x, seat e j x * ∫ z, seat e k (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) ∂gauss (Fin r)

theorem slide_meas (s : ℝ) : Measurable fun p : (Fin r → ℝ) × (Fin r → ℝ) => fun i => s * p.1 i + √(1 - s ^ 2) * p.2 i := by fun_prop
theorem mate_int (k) (x : Fin r → ℝ) : Integrable (fun z => seat e k (fun i => s * x i + √(1 - s ^ 2) * z i)) (gauss (Fin r)) :=
  Integrable.of_bound ((seat_meas k).comp ((slide_meas s).comp measurable_prodMk_left)).aestronglyMeasurable 1 (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact seat_abs k _)
theorem mate_meas (k) : Measurable fun x : Fin r → ℝ => ∫ z, seat e k (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) :=
  (((seat_meas k).comp (slide_meas s)).stronglyMeasurable.integral_prod_right' (ν := gauss (Fin r))).measurable
theorem mate_abs (k) (x : Fin r → ℝ) : |∫ z, seat e k (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r)| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := gauss (Fin r)) (f := fun z => seat e k (fun i => s * x i + √(1 - s ^ 2) * z i)) (C := 1) (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact seat_abs k _)
  simpa using this
theorem match_int (j k) : Integrable (fun x => seat e j x * ∫ z, seat e k (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r)) (gauss (Fin r)) :=
  Integrable.of_bound ((seat_meas j).mul (mate_meas k)).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_one₀ (seat_abs j x) (abs_nonneg _) (mate_abs k x))

theorem match_total : ∑ j, ∑ k, match2 e s j k = 1 := by
  have a (j) : ∑ k, match2 e s j k = ∫ x, seat e j x ∂gauss (Fin r) := by
    simp only [match2]
    rw [← integral_finsetSum _ fun k _ => match_int j k]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => mate_int k x]
    simp only [seat_sum, integral_const, probReal_univ, smul_eq_mul, mul_one]
  simp only [a]
  rw [← integral_finsetSum _ fun j _ => Integrable.of_bound (seat_meas j).aestronglyMeasurable 1 (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact seat_abs j x)]
  simp only [seat_sum, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- The trace of the prediction matrix through the chance of agreement. -/
theorem clue_match (h : Simplex r e) (hs : s ∈ Icc (0:ℝ) 1) : clue e (s • 1) = (r + 1 : ℝ) / r * ∑ j, match2 e s j j - 1 / r := by
  have b (i : Fin r) (x : Fin r → ℝ) : ballot e (axis i) (toLp 2 x) = ∑ j, ⟪axis i, e j⟫ * seat e j x := by
    rw [ballot, win, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold seat
    by_cases k : (toLp 2 x : Ev r) ∈ {x : Ev r | First e j x}
    · rw [indicator_of_mem k, indicator_of_mem k, mul_one]
    · rw [indicator_of_notMem k, indicator_of_notMem k, mul_zero, inner_zero_right]
  have c (i : Fin r) : agree (ballot e (axis i)) (s • 1) = ∑ j, ∑ k, ⟪axis i, e j⟫ * ⟪axis i, e k⟫ * match2 e s j k := by
    rw [agree_corr (ballot_within h (axis i)).mild hs.1 hs.2]
    simp only [b]
    have q : ∑ j, ∑ k, ⟪axis i, e j⟫ * ⟪axis i, e k⟫ * match2 e s j k = ∫ x, ∑ j, ∑ k, ⟪axis i, e j⟫ * ⟪axis i, e k⟫ * (seat e j x * ∫ z, seat e k (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r)) ∂gauss (Fin r) := by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (match_int j k).const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ fun k _ => (match_int j k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    rw [q]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_finsetSum _ fun k _ => (mate_int k x).const_mul _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]; ring
  have g (j k : Fin (r + 1)) : ∑ i, ⟪axis i, e j⟫ * ⟪axis i, e k⟫ = (r + 1 : ℝ) / r * (if j = k then 1 else 0) - 1 / r := by
    rw [← h.gram, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [axis, EuclideanSpace.inner_single_left, mul_comm]
  rw [clue_agree h]
  simp only [c]
  rw [Finset.sum_comm]
  have d (j) : ∑ i, ∑ k, ⟪axis i, e j⟫ * ⟪axis i, e k⟫ * match2 e s j k = (r + 1 : ℝ) / r * match2 e s j j - 1 / r * ∑ k, match2 e s j k := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [d]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, match_total, mul_one]

/-- The Gram matrix of the simplex vertices except one. -/
def tight (r : ℕ) : Matrix (Fin r) (Fin r) ℝ := fun l m => if l = m then 1 else -1 / r
/-- A bilinear form. -/
def bond (G : Matrix (Fin r) (Fin r) ℝ) (x y : Fin r → ℝ) : ℝ := ∑ l, ∑ m, G l m * x l * y m
/-- The integral over the product of two cones, in the coordinates along the edges. -/
def cone (r : ℕ) (s : ℝ) : ℝ := ∫ x, ∫ y, Real.exp (-(form (tight r) x + form (tight r) y - 2 * s * bond (tight r) x y) / 2) ∂orth r ∂orth r

/-- A linear change of variables. -/
theorem sub_lin {Λ : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hd : LinearMap.det Λ ≠ 0) {F : (Fin r → ℝ) → ℝ} (mF : Measurable F) : ∫ x, F x = |LinearMap.det Λ| * ∫ x, F (Λ x) := by
  have mL : Measurable Λ := Λ.continuous_of_finiteDimensional.measurable
  rw [← integral_map mL.aemeasurable mF.aestronglyMeasurable, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hd, abs_one, one_mul]

theorem orth_eq (r : ℕ) : orth r = volume.restrict (Set.univ.pi fun _ => Ioi (0:ℝ)) := by
  rw [volume_pi, Measure.restrict_pi_pi]; rfl

/-- The vector with given coordinates along the edges opposite to the other vertices. -/
def fan (e : Fin (r + 1) → Ev r) (j : Fin (r + 1)) : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x := ofLp (-∑ l, x l • e (j.succAbove l))
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, neg_add]; rfl
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_neg, RingHom.id_apply]; rfl

theorem fan_gap (h : Simplex r e) (j : Fin (r + 1)) (x : Fin r → ℝ) (l : Fin r) : ⟪e j, (toLp 2 (fan e j x) : Ev r)⟫ - ⟪e (j.succAbove l), (toLp 2 (fan e j x) : Ev r)⟫ = (r + 1 : ℝ) / r * x l := by
  have a : (toLp 2 (fan e j x) : Ev r) = -∑ l, x l • e (j.succAbove l) := rfl
  rw [a]
  simp only [inner_neg_right, inner_sum, inner_smul_right, h.gram, (Fin.succAbove_ne j _).symm, if_false, (Fin.succAbove_right_injective (p := j)).eq_iff]
  simp only [mul_zero, zero_sub, mul_sub, mul_ite, mul_one, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_neg_distrib, mul_neg]
  ring

theorem fan_inner (h : Simplex r e) (j : Fin (r + 1)) (x y : Fin r → ℝ) : ∑ i, fan e j x i * fan e j y i = bond (tight r) x y := by
  have a (x) : (toLp 2 (fan e j x) : Ev r) = -∑ l, x l • e (j.succAbove l) := rfl
  have b : ∑ i, fan e j x i * fan e j y i = ⟪(toLp 2 (fan e j x) : Ev r), toLp 2 (fan e j y)⟫ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  rw [b, a, a, inner_neg_neg, sum_inner, bond]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, inner_smul_right, h.gram, tight]
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  simp only [(Fin.succAbove_right_injective (p := j)).eq_iff, RCLike.conj_to_real]
  split_ifs
  · field_simp; ring
  · field_simp; ring

theorem form_bond (G : Matrix (Fin r) (Fin r) ℝ) (x : Fin r → ℝ) : form G x = bond G x x := rfl

theorem fan_det (h : Simplex r e) (j : Fin (r + 1)) : LinearMap.det (fan e j) ≠ 0 := by
  have inj : Function.Injective (fan e j) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext l
    have := fan_gap h j x l
    rw [hx] at this
    have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
    have c : (r + 1 : ℝ) / r ≠ 0 := by positivity
    simp only [toLp_zero, inner_zero_right, sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left c
  exact (LinearEquiv.ofInjectiveEndo _ inj).isUnit_det'.ne_zero

/-- In these coordinates the region of vertex `j` is the positive orthant. -/
theorem fan_seat (h : Simplex r e) (j : Fin (r + 1)) {c : ℝ} (c0 : 0 < c) {x : Fin r → ℝ} (hx : ∀ l, x l ≠ 0) : seat e j ((c • fan e j) x) = (Set.univ.pi fun _ : Fin r => Ioi (0:ℝ)).indicator (fun _ => 1) x := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have gap (l) : ⟪e j, (toLp 2 ((c • fan e j) x) : Ev r)⟫ - ⟪e (j.succAbove l), (toLp 2 ((c • fan e j) x) : Ev r)⟫ = c * ((r + 1 : ℝ) / r * x l) := by
    have a : (toLp 2 ((c • fan e j) x) : Ev r) = c • toLp 2 (fan e j x) := rfl
    rw [a, inner_smul_right, inner_smul_right, ← mul_sub, fan_gap h]
  have q : 0 < c * ((r + 1 : ℝ) / r) := by positivity
  have iff : First e j (toLp 2 ((c • fan e j) x)) ↔ x ∈ Set.univ.pi fun _ : Fin r => Ioi (0:ℝ) := by
    constructor
    · intro k l _
      have a := k.1 (j.succAbove l)
      have b := gap l
      have : 0 ≤ x l := by
        by_contra n
        push Not at n
        have := mul_neg_of_pos_of_neg q n
        linarith
      exact lt_of_le_of_ne this (hx l).symm
    · intro k
      have a (l) : ⟪e (j.succAbove l), (toLp 2 ((c • fan e j) x) : Ev r)⟫ < ⟪e j, (toLp 2 ((c • fan e j) x) : Ev r)⟫ := by
        have b := gap l
        have := mul_pos q (k l (mem_univ l))
        linarith
      refine ⟨fun i => ?_, fun i hi => ?_⟩
      · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
        · exact le_rfl
        · exact (a l).le
      · rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l, rfl⟩
        · exact absurd hi (lt_irrefl _)
        · exact a l
  unfold seat
  by_cases k : First e j (toLp 2 ((c • fan e j) x))
  · rw [indicator_of_mem (s := {x : Ev r | First e j x}) k, indicator_of_mem (iff.mp k)]
  · rw [indicator_of_notMem (s := {x : Ev r | First e j x}) k, indicator_of_notMem (fun q => k (iff.mpr q))]

theorem coords_ne : ∀ᵐ x : Fin r → ℝ, ∀ l, x l ≠ 0 := by
  rw [ae_all_iff]
  intro l
  have := Measure.ae_eval_ne (μ := fun _ : Fin r => (volume : Measure ℝ)) l 0
  exact this

/-- One change of variables. -/
theorem fan_change (h : Simplex r e) (j : Fin (r + 1)) {c : ℝ} (c0 : 0 < c) {F : (Fin r → ℝ) → ℝ} (mF : Measurable F) :
    ∫ x, seat e j x * F x = c ^ r * |LinearMap.det (fan e j)| * ∫ x, F ((c • fan e j) x) ∂orth r := by
  have d : LinearMap.det (c • fan e j) = c ^ r * LinearMap.det (fan e j) := by rw [LinearMap.det_smul, Module.finrank_fin_fun]
  have d0 : LinearMap.det (c • fan e j) ≠ 0 := by rw [d]; exact mul_ne_zero (pow_ne_zero _ c0.ne') (fan_det h j)
  rw [sub_lin d0 (F := fun x => seat e j x * F x) ((seat_meas j).mul mF), d, abs_mul, abs_of_pos (pow_pos c0 r), orth_eq, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [coords_ne] with x hx
  rw [fan_seat h j c0 hx]
  by_cases k : x ∈ Set.univ.pi fun _ : Fin r => Ioi (0:ℝ)
  · rw [indicator_of_mem k, indicator_of_mem k, one_mul]
  · rw [indicator_of_notMem k, indicator_of_notMem k, zero_mul]

theorem gauss_int' (F : (Fin r → ℝ) → ℝ) : ∫ x, F x ∂gauss (Fin r) = ∫ x, (∏ i, bell (x i)) * F x := by
  rw [Projection.Gibbs.gauss_dens, integral_withDensity_eq_integral_toReal_smul Projection.Gibbs.dens_meas.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (Projection.Gibbs.dens_nonneg x), smul_eq_mul]
  rfl

theorem pair_line (h0 : 0 ≤ s) (h1 : s < 1) (a b : ℝ) : bell (√(1 - s ^ 2) * a) * bell (√(1 - s ^ 2) * b) * dens s (√(1 - s ^ 2) * a) (√(1 - s ^ 2) * b) = (2 * Real.pi * √(1 - s ^ 2))⁻¹ * Real.exp (-(a * a + b * b - 2 * s * (a * b)) / 2) := by
  have q := room_pos h0 h1
  have c0 := Real.sqrt_pos.mpr q
  have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt q.le
  have p : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [bell_eq, bell_eq, dens]
  set c := √(1 - s ^ 2)
  have e : Real.exp (-(c * a) ^ 2 / 2) * Real.exp (-(c * b) ^ 2 / 2) * Real.exp ((2 * s * (c * a) * (c * b) - s ^ 2 * (c * a) ^ 2 - s ^ 2 * (c * b) ^ 2) / (2 * (1 - s ^ 2))) = Real.exp (-(a * a + b * b - 2 * s * (a * b)) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [← c2]
    have s2 : s ^ 2 = 1 - c ^ 2 := by rw [c2]; ring
    rw [s2]; field_simp; ring
  rw [← e, mul_inv, ← p]; ring

theorem bells_meas : Measurable fun x : Fin r → ℝ => ∏ i, bell (x i) := Finset.measurable_fun_prod _ fun i _ => bell_cont.measurable.comp (measurable_pi_apply i)
theorem denser_joint (s : ℝ) : Measurable fun p : (Fin r → ℝ) × (Fin r → ℝ) => denser s p.1 p.2 := by
  unfold denser dens; fun_prop

theorem weigh_meas {Λ : (Fin r → ℝ) → (Fin r → ℝ)} (mL : Measurable Λ) (s : ℝ) : Measurable fun x : Fin r → ℝ => ∫ y, (∏ i, bell (Λ y i)) * denser s x (Λ y) ∂orth r := by
  let f : (Fin r → ℝ) × (Fin r → ℝ) → ℝ := fun q => (∏ i, bell (q.2 i)) * denser s q.1 q.2
  have mf : Measurable f := Measurable.mul (Measurable.comp (g := fun x : Fin r → ℝ => ∏ i, bell (x i)) bells_meas measurable_snd) (denser_joint s)
  have b : Measurable fun p : (Fin r → ℝ) × (Fin r → ℝ) => (p.1, Λ p.2) := measurable_fst.prodMk (mL.comp measurable_snd)
  have c : StronglyMeasurable fun x : Fin r → ℝ => ∫ y, (fun p : (Fin r → ℝ) × (Fin r → ℝ) => f (p.1, Λ p.2)) (x, y) ∂orth r := StronglyMeasurable.integral_prod_right' (mf.comp b).stronglyMeasurable
  exact c.measurable

theorem double_change (hs : s ∈ Ico (0:ℝ) 1) {S : (Fin r → ℝ) → ℝ} (mS : Measurable S) {Λ : (Fin r → ℝ) → (Fin r → ℝ)} (mL : Measurable Λ) {C : ℝ} (ch : ∀ F : (Fin r → ℝ) → ℝ, Measurable F → ∫ x, S x * F x = C * ∫ x, F (Λ x) ∂orth r) :
    ∫ x, S x * ∫ z, S (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) ∂gauss (Fin r) = C * (C * ∫ x, ∫ y, (∏ i, bell (Λ x i)) * ((∏ i, bell (Λ y i)) * denser s (Λ x) (Λ y)) ∂orth r ∂orth r) := by
  have a (x : Fin r → ℝ) : ∫ z, S (fun i => s * x i + √(1 - s ^ 2) * z i) ∂gauss (Fin r) = C * ∫ y, (∏ i, bell (Λ y i)) * denser s x (Λ y) ∂orth r := by
    rw [denser_int hs.1 hs.2 mS x, gauss_int', ← ch (fun y => (∏ i, bell (y i)) * denser s x y) (bells_meas.mul (denser_meas s x))]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have b := ch (fun x => (∏ i, bell (x i)) * (C * ∫ y, (∏ i, bell (Λ y i)) * denser s x (Λ y) ∂orth r)) (bells_meas.mul ((weigh_meas mL s).const_mul C))
  rw [gauss_int']
  simp only [a]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => by ring)) (b.trans ?_)
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [integral_const_mul]; ring

theorem weight_cone (h : Simplex r e) (hs : s ∈ Ico (0:ℝ) 1) (j) {Λ : (Fin r → ℝ) → (Fin r → ℝ)} (hL : ∀ x i, Λ x i = √(1 - s ^ 2) * fan e j x i) (x y : Fin r → ℝ) :
    (∏ i, bell (Λ x i)) * ((∏ i, bell (Λ y i)) * denser s (Λ x) (Λ y)) = ((2 * Real.pi * √(1 - s ^ 2))⁻¹) ^ r * Real.exp (-(form (tight r) x + form (tight r) y - 2 * s * bond (tight r) x y) / 2) := by
  rw [denser, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [hL, pair_line hs.1 hs.2]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, fan_inner h, fan_inner h, fan_inner h, form_bond, form_bond]

/-- **The chance of agreement through the integral over the product of two cones.** -/
theorem match_cone (h : Simplex r e) (hs : s ∈ Ico (0:ℝ) 1) (j) : match2 e s j j = (LinearMap.det (fan e j) ^ 2 * ((2 * Real.pi)⁻¹) ^ r) * (√(1 - s ^ 2) ^ r * cone r s) := by
  have c0 := Real.sqrt_pos.mpr (room_pos hs.1 hs.2)
  have mL : Measurable (√(1 - s ^ 2) • fan e j) := (√(1 - s ^ 2) • fan e j).continuous_of_finiteDimensional.measurable
  have hL : ∀ x i, (√(1 - s ^ 2) • fan e j) x i = √(1 - s ^ 2) * fan e j x i := fun x i => rfl
  have ch : ∀ F : (Fin r → ℝ) → ℝ, Measurable F → ∫ x, seat e j x * F x = √(1 - s ^ 2) ^ r * |LinearMap.det (fan e j)| * ∫ x, F ((√(1 - s ^ 2) • fan e j) x) ∂orth r := fun F mF => fan_change h j c0 mF
  generalize hΛ : (⇑(√(1 - s ^ 2) • fan e j) : (Fin r → ℝ) → (Fin r → ℝ)) = Λ at mL hL ch
  rw [match2, double_change hs (seat_meas j) mL ch]
  simp only [weight_cone h hs j hL, integral_const_mul]
  rw [cone, ← sq_abs (LinearMap.det (fan e j)), mul_inv, mul_pow]
  generalize √(1 - s ^ 2) = c at c0
  have q : c⁻¹ ^ r * c ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ c0.ne', one_pow]
  generalize (2 * Real.pi)⁻¹ ^ r = w
  linear_combination (c ^ r * |LinearMap.det (fan e j)| ^ 2 * w * ∫ x, ∫ y, Real.exp (-(form (tight r) x + form (tight r) y - 2 * s * bond (tight r) x y) / 2) ∂orth r ∂orth r) * q

/-- **The trace of the prediction matrix**, for every number of centers. -/
theorem clue_cone (h : Simplex r e) : ∃ κ > 0, ∀ s ∈ Ico (0:ℝ) 1, clue e (s • 1) = κ * (√(1 - s ^ 2) ^ r * cone r s) - 1 / r := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  refine ⟨(r + 1 : ℝ) / r * ∑ j, LinearMap.det (fan e j) ^ 2 * ((2 * Real.pi)⁻¹) ^ r, mul_pos (by positivity) (Finset.sum_pos (fun j _ => mul_pos (by have := fan_det h j; positivity) (by positivity)) Finset.univ_nonempty), fun s hs => ?_⟩
  rw [clue_match h ⟨hs.1, hs.2.le⟩]
  simp only [match_cone h hs]
  rw [mul_assoc, Finset.sum_mul]
end GaussianCenters
#print axioms GaussianCenters.clue_match
#print axioms GaussianCenters.fan_change
#print axioms GaussianCenters.clue_cone
