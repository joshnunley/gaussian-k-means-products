import FiveReach
/-! **Lipschitz functions without a bound.** The agreement is continuous in the mean square, so scalar
paths are enough for them as well. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-- Measurable functions with linear growth. -/
structure Mild (C : ℝ) (f : Ev r → ℝ) : Prop where
  meas : Measurable f
  le : ∀ x, |f x| ≤ C * (1 + ‖x‖)

namespace Mild
variable {C C' : ℝ} {f g : Ev r → ℝ} (h : Mild C f)

theorem pos (h : Mild C f) : 0 ≤ C := by have := (abs_nonneg _).trans (h.le 0); simpa using this

theorem mul_int (h : Mild C f) (h' : Mild C' g) (R : Mt r) : Integrable (fun x => f x * g x) (gau R) := by
  have i : Integrable (fun x : Ev r => C * C' * (2 + 2 * ‖x‖ ^ 2)) (gau R) := ((integrable_const _).add ((gau_moment R 2).const_mul 2)).const_mul _
  refine i.mono' (h.meas.mul h'.meas).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have n := norm_nonneg x
  have a := mul_le_mul (h.le x) (h'.le x) (abs_nonneg _) (mul_nonneg h.pos (by linarith))
  have b : (1 + ‖x‖) * (1 + ‖x‖) ≤ 2 + 2 * ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have := mul_le_mul_of_nonneg_left b (mul_nonneg h.pos h'.pos)
  linarith

theorem int (h : Mild C f) (R : Mt r) : Integrable f (gau R) := by
  have := h.mul_int (g := fun _ => 1) (C' := 1) ⟨measurable_const, fun x => by have := norm_nonneg x; simp⟩ R
  simpa using this

theorem sq_int (h : Mild C f) (R : Mt r) : Integrable (fun x => f x ^ 2) (gau R) := by simpa [sq] using h.mul_int h R

theorem shift (h : Mild C f) (x : Ev r) : Mild (C * (1 + ‖x‖)) fun g => f (x + g) where
  meas := h.meas.comp (measurable_const_add x)
  le g := by
    refine (h.le _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.pos
    nlinarith [norm_add_le x g, norm_nonneg x, norm_nonneg g]

theorem add (h : Mild C f) (h' : Mild C' g) : Mild (C + C') fun x => f x + g x where
  meas := h.meas.add h'.meas
  le x := (abs_add_le _ _).trans ((add_le_add (h.le x) (h'.le x)).trans_eq (by ring))

theorem smul (h : Mild C f) (a : ℝ) : Mild (|a| * C) fun x => a * f x where
  meas := h.meas.const_mul a
  le x := by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.le x) (abs_nonneg a)

theorem sub (h : Mild C f) (h' : Mild C' g) : Mild (C + C') fun x => f x - g x where
  meas := h.meas.sub h'.meas
  le x := (abs_sub _ _).trans ((add_le_add (h.le x) (h'.le x)).trans_eq (by ring))

theorem avg (h : Mild C f) (R : Mt r) : Mild (C * (1 + ∫ g, ‖g‖ ∂gau R)) fun x => ∫ g, f (x + g) ∂gau R where
  meas := by
    have : Measurable fun p : Ev r × Ev r => f (p.1 + p.2) := h.meas.comp (measurable_fst.add measurable_snd)
    exact this.stronglyMeasurable.integral_prod_right.measurable
  le x := by
    have m : Integrable (fun g : Ev r => ‖g‖) (gau R) := by simpa using gau_moment R 1
    have m0 : 0 ≤ ∫ g, ‖g‖ ∂gau R := integral_nonneg fun _ => norm_nonneg _
    have i : Integrable (fun g : Ev r => C * (1 + ‖x‖ + ‖g‖)) (gau R) := ((integrable_const _).add m).const_mul _
    have a : |∫ g, f (x + g) ∂gau R| ≤ ∫ g, C * (1 + ‖x‖ + ‖g‖) ∂gau R := by
      refine norm_integral_le_of_norm_le (f := fun g => f (x + g)) i (Eventually.of_forall fun g => ?_)
      rw [Real.norm_eq_abs]
      exact (h.le _).trans (mul_le_mul_of_nonneg_left (by linarith [norm_add_le x g]) h.pos)
    refine a.trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) m, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h.pos
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [mul_nonneg (norm_nonneg x) m0]
end Mild

/-- Two steps of a Gaussian. -/
theorem gau_twice {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) {f : Ev r → ℝ} (h : Integrable f (gau (1 : Mt r))) :
    Integrable (fun p : Ev r × Ev r => f (p.1 + p.2)) ((gau R).prod (gau (1 - R))) ∧ ∫ x, ∫ g, f (x + g) ∂gau (1 - R) ∂gau R = ∫ x, f x ∂gau (1 : Mt r) := by
  have c := gau_conv (nonneg_iff_posSemidef.mp h0) (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1))
  rw [add_sub_cancel] at c
  have m : AEMeasurable (fun p : Ev r × Ev r => p.1 + p.2) ((gau R).prod (gau (1 - R))) := (measurable_fst.add measurable_snd).aemeasurable
  rw [← c] at h ⊢
  have i : Integrable (fun p : Ev r × Ev r => f (p.1 + p.2)) ((gau R).prod (gau (1 - R))) := (integrable_map_measure h.aestronglyMeasurable m).mp h
  refine ⟨i, ?_⟩
  rw [Measure.conv, integral_map m h.aestronglyMeasurable, integral_prod _ i]

/-- The average does not raise the second moment. -/
theorem avg_sq {C : ℝ} {f : Ev r → ℝ} (h : Mild C f) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) : ∫ x, (∫ g, f (x + g) ∂gau (1 - R)) ^ 2 ∂gau R ≤ ∫ x, f x ^ 2 ∂gau (1 : Mt r) := by
  obtain ⟨i, e⟩ := gau_twice h0 h1 (h.sq_int 1)
  rw [← e]
  refine integral_mono ((h.avg _).sq_int R) i.integral_prod_left fun x => ?_
  have s := h.shift x
  have q : 0 ≤ ∫ g, (f (x + g) - ∫ g', f (x + g') ∂gau (1 - R)) ^ 2 ∂gau (1 - R) := integral_nonneg fun _ => sq_nonneg _
  set m := ∫ g', f (x + g') ∂gau (1 - R)
  have e2 (g : Ev r) : (f (x + g) - m) ^ 2 = f (x + g) ^ 2 - 2 * m * f (x + g) + m ^ 2 := by ring
  simp only [e2] at q
  have i3 : Integrable (fun g => f (x + g) ^ 2 - 2 * m * f (x + g)) (gau (1 - R)) := (s.sq_int _).sub ((s.int _).const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub (s.sq_int _) ((s.int _).const_mul _), integral_const_mul] at q
  simp only [integral_const, probReal_univ, one_smul] at q
  change m ^ 2 ≤ ∫ g, f (x + g) ^ 2 ∂gau (1 - R)
  linarith

/-- **The agreement is continuous in the mean square.** -/
theorem agree_close {C C' : ℝ} {f g : Ev r → ℝ} (h : Mild C f) (h' : Mild C' g) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) {t : ℝ} (ht : 0 < t) :
    |agree f R - agree g R| ≤ t / 2 * (∫ x, (f x - g x) ^ 2 ∂gau (1 : Mt r)) + t⁻¹ / 2 * ∫ x, (f x + g x) ^ 2 ∂gau (1 : Mt r) := by
  have a := h.avg (1 - R)
  have b := h'.avg (1 - R)
  have s := avg_sq (h.sub h') h0 h1
  have p := avg_sq (h.add h') h0 h1
  have e1 (x : Ev r) : ∫ z, (f (x + z) - g (x + z)) ∂gau (1 - R) = (∫ z, f (x + z) ∂gau (1 - R)) - ∫ z, g (x + z) ∂gau (1 - R) := integral_sub ((h.shift x).int _) ((h'.shift x).int _)
  have e2 (x : Ev r) : ∫ z, (f (x + z) + g (x + z)) ∂gau (1 - R) = (∫ z, f (x + z) ∂gau (1 - R)) + ∫ z, g (x + z) ∂gau (1 - R) := integral_add ((h.shift x).int _) ((h'.shift x).int _)
  simp only [e1] at s
  simp only [e2] at p
  rw [agree, agree, ← integral_sub (a.sq_int R) (b.sq_int R)]
  have i1 := ((a.sub b).sq_int R).const_mul (t / 2)
  have i2 := ((a.add b).sq_int R).const_mul (t⁻¹ / 2)
  refine (norm_integral_le_of_norm_le (f := fun x => (∫ z, f (x + z) ∂gau (1 - R)) ^ 2 - (∫ z, g (x + z) ∂gau (1 - R)) ^ 2) (i1.add i2) (Eventually.of_forall fun x => ?_)).trans ?_
  · set u := ∫ z, f (x + z) ∂gau (1 - R)
    set v := ∫ z, g (x + z) ∂gau (1 - R)
    have q : u ^ 2 - v ^ 2 = (u - v) * (u + v) := by ring
    rw [Real.norm_eq_abs, q, abs_mul, Pi.add_apply]
    change |u - v| * |u + v| ≤ t / 2 * (u - v) ^ 2 + t⁻¹ / 2 * (u + v) ^ 2
    have t1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
    have := sq_nonneg (t * |u - v| - |u + v|)
    have k : t * (|u - v| * |u + v|) ≤ t * (t / 2 * (u - v) ^ 2 + t⁻¹ / 2 * (u + v) ^ 2) := by
      have e : t * (t / 2 * (u - v) ^ 2 + t⁻¹ / 2 * (u + v) ^ 2) = (t * t⁻¹) / 2 * (u + v) ^ 2 + t ^ 2 / 2 * (u - v) ^ 2 := by ring
      rw [e, t1, ← sq_abs (u - v), ← sq_abs (u + v)]; nlinarith
    exact le_of_mul_le_mul_left k ht
  · simp only [Pi.add_apply]
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left s (by positivity)) (mul_le_mul_of_nonneg_left p (by positivity))

theorem agree_sub_const {C : ℝ} {f : Ev r → ℝ} (h : Mild C f) (m : ℝ) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) : agree (fun x => f x - m) R = agree f R - 2 * m * (∫ x, f x ∂gau (1 : Mt r)) + m ^ 2 := by
  have a := h.avg (1 - R)
  have e (x : Ev r) : ∫ z, (f (x + z) - m) ∂gau (1 - R) = (∫ z, f (x + z) ∂gau (1 - R)) - m := by
    rw [integral_sub ((h.shift x).int _) (integrable_const _)]; simp
  rw [agree]
  simp only [e]
  have q (u : ℝ) : (u - m) ^ 2 = u ^ 2 - 2 * m * u + m ^ 2 := by ring
  simp only [q]
  have i3 : Integrable (fun x => (∫ z, f (x + z) ∂gau (1 - R)) ^ 2 - 2 * m * ∫ z, f (x + z) ∂gau (1 - R)) (gau R) := (a.sq_int R).sub ((a.int R).const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub (a.sq_int R) ((a.int R).const_mul _), integral_const_mul, (gau_twice h0 h1 (h.int 1)).2]
  simp [agree]
end GaussianCenters
#print axioms GaussianCenters.agree_close
