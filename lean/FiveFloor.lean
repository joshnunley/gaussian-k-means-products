import FiveCurve
import FiveIso
/-! **The cost and the gain of a scalar path** in terms of its curve `u ↦ ∫ (1 - max u (y t)) dt`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (at_pos at_cap at_mono)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-- The mean diagonal of a path over time. -/
def lift (p : Path r) (t : ℝ) : ℝ := avg (p.at' t)
/-- The curve of a path. -/
def fall (p : Path r) (u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, (1 - max u (lift p t))

theorem lift_mono (p : Path r) : Monotone (lift p) := fun _ _ h => avg_mono (at_mono p h)
theorem lift_nonneg (p : Path r) (t : ℝ) : 0 ≤ lift p t := avg_nonneg (at_pos p t)
theorem lift_one (hr : 0 < r) (p : Path r) (t : ℝ) : lift p t ≤ 1 := by have := avg_mono (at_cap p t); rwa [avg_one hr] at this

theorem fall_int (p : Path r) (u a b : ℝ) : IntervalIntegrable (fun t => 1 - max u (lift p t)) volume a b := by
  have : Antitone fun t => 1 - max u (lift p t) := fun s t h => sub_le_sub_left (max_le_max le_rfl (lift_mono p h)) 1
  exact this.intervalIntegrable

/-! ### The curve is admissible -/

theorem fall_anti (p : Path r) : Antitone (fall p) := fun u v h =>
  intervalIntegral.integral_mono_on zero_le_one (fall_int p v 0 1) (fall_int p u 0 1) fun _ _ => sub_le_sub_left (max_le_max h le_rfl) 1

theorem fall_nonneg (hr : 0 < r) (p : Path r) {u : ℝ} (hu : u ≤ 1) : 0 ≤ fall p u :=
  intervalIntegral.integral_nonneg zero_le_one fun t _ => sub_nonneg.mpr (max_le hu (lift_one hr p t))

theorem fall_le (p : Path r) (u : ℝ) : fall p u ≤ 1 - u := by
  have := intervalIntegral.integral_mono_on zero_le_one (fall_int p u 0 1) (intervalIntegrable_const (c := 1 - u)) fun t _ => sub_le_sub_left (le_max_left u (lift p t)) 1
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at this; exact this

theorem fall_cont (p : Path r) : Continuous (fall p) := by
  have : LipschitzWith 1 (fall p) := LipschitzWith.of_le_add fun u v => by
    have a : fall p u - fall p v ≤ dist u v := by
      rw [fall, fall, ← intervalIntegral.integral_sub (fall_int p u 0 1) (fall_int p v 0 1)]
      have := intervalIntegral.integral_mono_on zero_le_one ((fall_int p u 0 1).sub (fall_int p v 0 1)) (intervalIntegrable_const (c := dist u v)) fun t _ => by
        have := abs_max_sub_max_le_abs v u (lift p t)
        rw [Real.dist_eq, abs_sub_comm]
        have := le_abs_self (max v (lift p t) - max u (lift p t)); linarith
      simpa using this
    linarith
  exact this.continuous

theorem fall_concave (p : Path r) : ConcaveOn ℝ univ (fall p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rw [fall, fall, fall, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((fall_int p u 0 1).const_mul a) ((fall_int p v 0 1).const_mul b)]
  refine intervalIntegral.integral_mono_on zero_le_one (((fall_int p u 0 1).const_mul a).add ((fall_int p v 0 1).const_mul b)) (fall_int p _ 0 1) fun t _ => ?_
  have : max (a * u + b * v) (lift p t) ≤ a * max u (lift p t) + b * max v (lift p t) := by
    refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) ?_
    calc lift p t = a * lift p t + b * lift p t := by rw [← add_mul, hab, one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  nlinarith

/-! ### The gain -/

theorem gain_curve {c : ℕ → ℝ} (h : Curve c) (hr : 0 < r) (p : Path r) {k : ℝ} {G : Mt r → ℝ} (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) (hp : Flat p) :
    gain G p = ∫ u in (0:ℝ)..1, ser (up (up c)) u * fall p u := by
  have at_flat {t : ℝ} (ht : 0 ≤ t) : p.at' t = lift p t • 1 := by
    obtain ⟨j, hj⟩ := last_jump p ht
    rw [lift, at_value p hj]; exact hp j
  have a (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : G (p.at' t) = ser c (lift p t) + k := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [at_flat ht.1, hG _ ⟨lift_nonneg p t, lift_one hr p t⟩]
  have o : G 1 = ser c 1 + k := by have := hG 1 ⟨zero_le_one, le_rfl⟩; rwa [one_smul] at this
  have m : ContinuousOn (ser c) (Icc 0 1) := ser_cont h.nonneg h.summable
  have mono : MonotoneOn (ser c) (Icc 0 1) := fun x hx y hy hxy => by
    have := (ser_int h.nonneg h.summable hx.1 hxy hy.2).2
    have q : 0 ≤ ∫ u in x..y, ser (up c) u := intervalIntegral.integral_nonneg hxy fun u hu => ser_nonneg (up_nonneg h.nonneg) (hx.1.trans hu.1)
    linarith
  have mi : Monotone fun t => ser c (lift p t) := fun s t hst => mono ⟨lift_nonneg p s, lift_one hr p s⟩ ⟨lift_nonneg p t, lift_one hr p t⟩ (lift_mono p hst)
  have i1 : IntervalIntegrable (fun t => ser c (lift p t)) volume 0 1 := mi.intervalIntegrable
  rw [gain_eq, intervalIntegral.integral_congr a, intervalIntegral.integral_add i1 intervalIntegrable_const, o]
  have e : ∫ t in (0:ℝ)..1, (ser c 1 - ser c (lift p t)) = ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ser (up (up c)) u * (1 - max u (lift p t)) :=
    intervalIntegral.integral_congr fun t _ => (h.above (lift_nonneg p t) (lift_one hr p t)).symm
  rw [intervalIntegral.integral_sub intervalIntegrable_const i1] at e
  have f : ∫ t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, ser (up (up c)) u * (1 - max u (lift p t)) = ∫ u in (0:ℝ)..1, ∫ t in (0:ℝ)..1, ser (up (up c)) u * (1 - max u (lift p t)) := by
    simp only [intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
    refine integral_integral_swap ?_
    have b := h.bend_int
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at b
    have b2 : Integrable (fun z : ℝ × ℝ => ser (up (up c)) z.2) ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc (0:ℝ) 1))) := b.comp_snd _
    have mm : Measurable fun z : ℝ × ℝ => 1 - max z.2 (lift p z.1) := measurable_const.sub (measurable_snd.max ((lift_mono p).measurable.comp measurable_fst))
    refine b2.mul_bdd (c := 1) mm.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    have l0 := lift_nonneg p z.1
    have l1 := lift_one hr p z.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (max_le hz.2.2 l1))]
    linarith [le_max_right z.2 (lift p z.1)]
  rw [f] at e
  simp only [intervalIntegral.integral_const_mul] at e
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at e ⊢
  rw [show ∫ u in (0:ℝ)..1, ser (up (up c)) u * fall p u = ∫ u in (0:ℝ)..1, ser (up (up c)) u * ∫ t in (0:ℝ)..1, (1 - max u (lift p t)) from rfl, ← e]
  ring
end GaussianCenters
#print axioms GaussianCenters.gain_curve
