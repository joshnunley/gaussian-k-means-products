import FiveLoose
/-! **Splitting off a centered part** of a potential with linear growth. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ} {C K : ℝ} {d : ℕ}

/-- The second moment with an exponential weight. -/
def tail (G : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) : ℝ := ∫ p, G p.1 p.2 ^ 2 * Real.exp |G p.1 p.2| ∂ν.prod (gauss (Fin r))

theorem exp_second (x : ℝ) : Real.exp x ≤ 1 + x + x ^ 2 * Real.exp |x| := by
  have a := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add, Complex.norm_real, Real.norm_eq_abs, sq_abs] at a
  have e : Complex.exp (x : ℂ) - (1 + (x : ℂ)) = ((Real.exp x - (1 + x) : ℝ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs] at a
  have := (abs_le.mp a).2
  linarith

namespace Loose
variable [Nonempty Y]

theorem weight_int (h : Loose C G) (c : ℝ) (k : ℕ) : Integrable (fun p : Y × (Fin r → ℝ) => |G p.1 p.2| ^ k * Real.exp (c * |G p.1 p.2|)) (ν.prod (gauss (Fin r))) := by
  have g := ((gauss_exp (|c| * C) k r).const_mul (C ^ k)).comp_snd ν
  have m : Measurable fun p : Y × (Fin r → ℝ) => |G p.1 p.2| := h.meas.abs
  refine g.mono' ((m.pow_const k).mul (m.const_mul c).exp).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have a : |G p.1 p.2| ≤ C * (‖(toLp 2 p.2 : Ev r)‖ + 1) := (h.le p.1 p.2).trans_eq (by ring)
  have n0 := norm_nonneg (toLp 2 p.2 : Ev r)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, Real.abs_exp]
  have b : c * |G p.1 p.2| ≤ |c| * C * (‖(toLp 2 p.2 : Ev r)‖ + 1) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg _)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left a (abs_nonneg c)
  have e : |G p.1 p.2| ^ k ≤ C ^ k * (‖(toLp 2 p.2 : Ev r)‖ + 1) ^ k := by rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) a k
  calc _ ≤ (C ^ k * (‖(toLp 2 p.2 : Ev r)‖ + 1) ^ k) * Real.exp (|c| * C * (‖(toLp 2 p.2 : Ev r)‖ + 1)) := mul_le_mul e (Real.exp_le_exp.mpr b) (Real.exp_pos _).le (mul_nonneg (pow_nonneg h.pos k) (by positivity))
    _ = _ := by ring

theorem tail_int (h : Loose C G) : Integrable (fun p : Y × (Fin r → ℝ) => G p.1 p.2 ^ 2 * Real.exp |G p.1 p.2|) (ν.prod (gauss (Fin r))) := by
  simpa using h.weight_int (ν := ν) 1 2

theorem val_int (h : Loose C G) : Integrable (fun p : Y × (Fin r → ℝ) => G p.1 p.2) (ν.prod (gauss (Fin r))) := by
  have := h.weight_int (ν := ν) 0 1
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at this
  exact (integrable_norm_iff (show AEStronglyMeasurable (fun p : Y × (Fin r → ℝ) => G p.1 p.2) _ from h.meas.aestronglyMeasurable)).mp this

theorem exp_int (h : Loose C G) (t : ℝ) : Integrable (fun p : Y × (Fin r → ℝ) => Real.exp (t * G p.1 p.2)) (ν.prod (gauss (Fin r))) := by
  have := h.weight_int (ν := ν) |t| 0
  simp only [pow_zero, one_mul] at this
  refine this.mono' (h.meas.const_mul t).exp.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, ← abs_mul]
  exact Real.exp_le_exp.mpr (le_abs_self _)

/-- The exponential moment of a small centered potential. -/
theorem small_moment (h : Loose C G) (cen : ∫ p, G p.1 p.2 ∂ν.prod (gauss (Fin r)) = 0) {t : ℝ} (ht : |t| ≤ 1) :
    ∫ p, Real.exp (t * G p.1 p.2) ∂ν.prod (gauss (Fin r)) ≤ Real.exp (t ^ 2 * tail G ν) := by
  have i1 : Integrable (fun p : Y × (Fin r → ℝ) => 1 + t * G p.1 p.2) (ν.prod (gauss (Fin r))) := (integrable_const _).add (h.val_int.const_mul t)
  have i2 := (h.tail_int (ν := ν)).const_mul (t ^ 2)
  have m := integral_mono (h.exp_int (ν := ν) t) (i1.add i2) fun p => by
    have a := exp_second (t * G p.1 p.2)
    have b : |t * G p.1 p.2| ≤ |G p.1 p.2| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht
    have c := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (show 0 ≤ (t * G p.1 p.2) ^ 2 by positivity)
    simp only [Pi.add_apply]
    calc _ ≤ _ := a
      _ ≤ 1 + t * G p.1 p.2 + (t * G p.1 p.2) ^ 2 * Real.exp |G p.1 p.2| := by linarith
      _ = _ := by ring
  simp only [Pi.add_apply] at m
  rw [integral_add i1 i2, integral_add (integrable_const _) (h.val_int.const_mul t), integral_const_mul, cen, integral_const_mul] at m
  simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero] at m
  refine m.trans ?_
  have := Real.add_one_le_exp (t ^ 2 * tail G ν)
  rw [tail] at this ⊢; linarith

variable {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ] {n : ℕ}

/-- The law of the value of a row at a frame. -/
theorem row_law (hd : r ≤ d) (u : St d (Fin r)) : MeasurePreserving (fun p : Y × (Fin d → ℝ) => (p.1, (fr u)ᵀ *ᵥ p.2)) (ν.prod (gauss (Fin d))) (ν.prod (gauss (Fin r))) :=
  (MeasurePreserving.id ν).prod (frame_gauss hd u.2)

/-- **The mean log normalizer of a centered potential** is of second order. -/
theorem free_small (h : Loose C G) (cen : ∫ p, G p.1 p.2 ∂ν.prod (gauss (Fin r)) = 0) (hd : r ≤ d) {t : ℝ} (ht : |t| ≤ 1) :
    free G ν ρ n t ≤ n * (t ^ 2 * tail G ν) := by
  set M := ∫ p, Real.exp (t * G p.1 p.2) ∂ν.prod (gauss (Fin r)) with hM
  have M0 : 0 < M := integral_exp_pos (h.exp_int t)
  have rowint (u : St d (Fin r)) : Integrable (fun p : Y × (Fin d → ℝ) => Real.exp (t * rowval G p u)) (ν.prod (gauss (Fin d))) ∧ ∫ p : Y × (Fin d → ℝ), Real.exp (t * rowval G p u) ∂ν.prod (gauss (Fin d)) = M := by
    have q := row_law (ν := ν) hd u
    refine ⟨q.integrable_comp_of_integrable (h.exp_int t), ?_⟩
    have := integral_map (μ := ν.prod (gauss (Fin d))) q.measurable.aemeasurable (f := fun p : Y × (Fin r → ℝ) => Real.exp (t * G p.1 p.2)) (h.meas.const_mul t).exp.aestronglyMeasurable
    rw [q.map_eq] at this
    exact this.symm
  have e (z : Fin n → Y × (Fin d → ℝ)) (u) : Real.exp (heat G t z u) = ∏ i, Real.exp (t * rowval G (z i) u) := by rw [heat, Real.exp_sum]
  have allint (u : St d (Fin r)) : Integrable (fun z : Fin n → Y × (Fin d → ℝ) => Real.exp (heat G t z u)) (rowlaw ν n d) ∧ ∫ z : Fin n → Y × (Fin d → ℝ), Real.exp (heat G t z u) ∂rowlaw ν n d = M ^ n := by
    simp only [e]
    refine ⟨Integrable.fintype_prod fun i => (rowint u).1, ?_⟩
    rw [integral_fintype_prod_eq_prod (fun (_ : Fin n) (p : Y × (Fin d → ℝ)) => Real.exp (t * rowval G p u)), Finset.prod_congr rfl fun i _ => (rowint u).2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have mj := (heat_joint (d := d) (n := n) h.meas t).exp
  have ij : Integrable (fun p : (Fin n → Y × (Fin d → ℝ)) × St d (Fin r) => Real.exp (heat G t p.1 p.2)) ((rowlaw ν n d).prod ρ) := by
    refine (integrable_prod_iff' mj.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun u => (allint u).1, ?_⟩
    refine (integrable_const (M ^ n)).congr (Eventually.of_forall fun u => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, Real.abs_exp]
    exact (allint u).2.symm
  have tot : ∫ z, ∫ u, Real.exp (heat G t z u) ∂ρ ∂rowlaw ν n d = M ^ n := by
    rw [integral_integral_swap ij]
    simp only [(allint _).2, integral_const, probReal_univ, one_smul]
  have Mn : 0 < M ^ n := pow_pos M0 n
  have pt (z : Fin n → Y × (Fin d → ℝ)) : lz ρ (heat G t z) ≤ (M ^ n)⁻¹ * (∫ u, Real.exp (heat G t z u) ∂ρ) - 1 + Real.log (M ^ n) := by
    have p := integral_exp_pos (GaussianCenters.exp_int (heat_left h.meas t z) (heat_le h t z) ρ)
    have := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr Mn) p)
    rw [Real.log_mul (inv_pos.mpr Mn).ne' p.ne', Real.log_inv] at this
    rw [lz]; linarith
  have i1 := ij.integral_prod_left.const_mul (M ^ n)⁻¹
  have m := integral_mono (free_int (ρ := ρ) (ν := ν) (n := n) h t) ((i1.sub (integrable_const 1)).add (integrable_const (Real.log (M ^ n)))) pt
  simp only [Pi.add_apply, Pi.sub_apply] at m
  have i3 : Integrable (fun z => (M ^ n)⁻¹ * (∫ u, Real.exp (heat G t z u) ∂ρ) - 1) (rowlaw ν n d) := i1.sub (integrable_const 1)
  rw [integral_add i3 (integrable_const _), integral_sub i1 (integrable_const _), integral_const_mul, tot] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  rw [inv_mul_cancel₀ Mn.ne', sub_self, zero_add, Real.log_pow] at m
  refine m.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  have := Real.log_le_log M0 (h.small_moment cen ht)
  rwa [Real.log_exp] at this
end Loose

/-- **Splitting off a centered part.** -/
theorem free_split [Nonempty Y] (hF : Loose C F) (hG : Loose K G) (cen : ∫ p, G p.1 p.2 ∂ν.prod (gauss (Fin r)) = 0) (hd : r ≤ d) {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ] {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q) {t : ℝ} (ht : |q * t| ≤ 1) :
    free (fun y x => F y x + G y x) ν ρ n t ≤ p⁻¹ * free F ν ρ n (p * t) + n * (q * t ^ 2 * tail G ν) := by
  have qp := hpq.symm.pos
  have hS : Loose (C + K) fun y x => F y x + G y x := ⟨hF.meas.add hG.meas, fun y x => (abs_add_le _ _).trans ((add_le_add (hF.le y x) (hG.le y x)).trans_eq (by ring))⟩
  have pt (z : Fin n → Y × (Fin d → ℝ)) : lz ρ (heat (fun y x => F y x + G y x) t z) ≤ p⁻¹ * lz ρ (heat F (p * t) z) + q⁻¹ * lz ρ (heat G (q * t) z) := by
    have h := lz_holder (σ := ρ) (heat_left hF.meas t z) (heat_left hG.meas t z) (heat_le hF t z) (heat_le hG t z) hpq
    have e0 : (fun u => heat F t z u + heat G t z u) = heat (fun y x => F y x + G y x) t z := by
      funext u; simp only [heat, rowval, ← Finset.sum_add_distrib, mul_add]
    have e1 (H : Y → (Fin r → ℝ) → ℝ) (s : ℝ) : (fun u => s * heat H t z u) = heat H (s * t) z := by
      funext u; simp only [heat, Finset.mul_sum, mul_assoc]
    rwa [e0, e1, e1] at h
  have i1 := (free_int (ρ := ρ) (ν := ν) (n := n) hF (p * t)).const_mul p⁻¹
  have i2 := (free_int (ρ := ρ) (ν := ν) (n := n) hG (q * t)).const_mul q⁻¹
  have m := integral_mono (free_int (ρ := ρ) (ν := ν) (n := n) hS t) (i1.add i2) pt
  simp only [Pi.add_apply] at m
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at m
  have s := mul_le_mul_of_nonneg_left (hG.free_small (ρ := ρ) (n := n) cen hd ht) (inv_nonneg.mpr qp.le)
  have e : q⁻¹ * (n * ((q * t) ^ 2 * tail G ν)) = n * (q * t ^ 2 * tail G ν) := by field_simp
  rw [e] at s
  change free _ ν ρ n t ≤ p⁻¹ * free F ν ρ n (p * t) + q⁻¹ * free G ν ρ n (q * t) at m
  linarith
end GaussianCenters
#print axioms GaussianCenters.free_split
