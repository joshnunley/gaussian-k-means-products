import FiveToll
/-! **The integral formula.** The least value over admissible curves and the lower bound for scalar paths. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {c : ℕ → ℝ}

/-- Continuous nonincreasing concave nonnegative functions on the unit interval, positive before one. -/
structure Adm (b : ℝ → ℝ) : Prop where
  cont : ContinuousOn b (Icc 0 1)
  anti : AntitoneOn b (Icc 0 1)
  conc : ConcaveOn ℝ (Icc 0 1) b
  nonneg : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ b s
  pos : ∀ s ∈ Ico (0:ℝ) 1, 0 < b s

/-- Admissible curves with a finite value. -/
structure Good (b : ℝ → ℝ) : Prop extends Adm b where
  recip : IntervalIntegrable (fun s => (b s)⁻¹) volume 0 1

/-- The value of a curve, for the second derivative with the coefficients `up (up c)`. -/
def energy (c : ℕ → ℝ) (b : ℝ → ℝ) : ℝ := 1 / 2 * ∫ s in (0:ℝ)..1, (ser (up (up c)) s * b s + (b s)⁻¹)

/-- **The least value.** -/
def width (c : ℕ → ℝ) : ℝ := sInf (energy c '' {b | Good b})

theorem Good.bend (h : Curve c) {b : ℝ → ℝ} (hb : Adm b) : IntervalIntegrable (fun s => ser (up (up c)) s * b s) volume 0 1 :=
  h.bend_int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hb.cont)

theorem energy_nonneg (h : Curve c) {b : ℝ → ℝ} (hb : Adm b) : 0 ≤ energy c b :=
  mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun s hs => add_nonneg (mul_nonneg (h.bend_nonneg hs.1) (hb.nonneg s hs)) (inv_nonneg.mpr (hb.nonneg s hs)))

theorem width_bdd (h : Curve c) : BddBelow (energy c '' {b | Good b}) := ⟨0, by rintro _ ⟨b, hb, rfl⟩; exact energy_nonneg h hb.toAdm⟩

theorem width_le (h : Curve c) {b : ℝ → ℝ} (hb : Good b) : width c ≤ energy c b := csInf_le (width_bdd h) ⟨b, hb, rfl⟩

theorem const_good : Good fun _ => 1 where
  cont := continuousOn_const
  anti := fun _ _ _ _ _ => le_rfl
  conc := concaveOn_const 1 (convex_Icc 0 1)
  nonneg _ _ := zero_le_one
  pos _ _ := zero_lt_one
  recip := by simp

theorem Adm.scale {b : ℝ → ℝ} (h : Adm b) {t : ℝ} (ht : 0 < t) : Adm fun s => t * b s where
  cont := continuousOn_const.mul h.cont
  anti := fun x hx y hy hxy => mul_le_mul_of_nonneg_left (h.anti hx hy hxy) ht.le
  conc := by simpa [smul_eq_mul] using h.conc.smul ht.le
  nonneg s hs := mul_nonneg ht.le (h.nonneg s hs)
  pos s hs := mul_pos ht (h.pos s hs)

theorem Good.scale {b : ℝ → ℝ} (h : Good b) {t : ℝ} (ht : 0 < t) : Good fun s => t * b s where
  toAdm := h.toAdm.scale ht
  recip := by simp only [mul_inv]; exact h.recip.const_mul _

theorem raised_good (hr : 0 < r) (p : Path r) {δ : ℝ} (hδ : 0 < δ) : Good fun u => fall p u + δ where
  cont := ((fall_cont p).add continuous_const).continuousOn
  anti := fun _ _ _ _ h => add_le_add (fall_anti p h) le_rfl
  conc := ((fall_concave p).subset (subset_univ _) (convex_Icc 0 1)).add_const δ
  nonneg s hs := add_nonneg (fall_nonneg hr p hs.2) hδ.le
  pos s hs := add_pos_of_nonneg_of_pos (fall_nonneg hr p hs.2.le) hδ
  recip := (((fall_cont p).add continuous_const).continuousOn.inv₀ fun x hx => by
    rw [uIcc_of_le zero_le_one] at hx; exact (add_pos_of_nonneg_of_pos (fall_nonneg hr p hx.2) hδ).ne').intervalIntegrable

/-- **The lower bound for a scalar path** at the scale `β`. -/
theorem width_path (h : Curve c) (hr : 0 < r) (p : Path r) (hp : Flat p) {k : ℝ} {G : Mt r → ℝ} (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    β * √r * width c ≤ p.A + β ^ 2 * gain G p / 2 + r * Real.log ((1 + δ) / δ) / 2 + β ^ 2 * δ * ser (up c) 1 / 2 := by
  have r0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have q0 : 0 < √(r:ℝ) := Real.sqrt_pos.mpr r0
  have qq : √(r:ℝ) * √r = r := Real.mul_self_sqrt r0.le
  have g := raised_good hr p hδ
  have w := width_le h (g.scale (div_pos hβ q0))
  have i1 := Good.bend h g.toAdm
  have i2 := g.recip
  have e : energy c (fun s => β / √r * (fall p s + δ)) = 1 / 2 * (β / √r * (∫ s in (0:ℝ)..1, ser (up (up c)) s * (fall p s + δ)) + √r / β * ∫ s in (0:ℝ)..1, (fall p s + δ)⁻¹) := by
    rw [energy]
    congr 1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [mul_inv, inv_div]; ring
  have e2 : ∫ s in (0:ℝ)..1, ser (up (up c)) s * (fall p s + δ) = gain G p + δ * ser (up c) 1 := by
    have a := (ser_int (up_nonneg h.nonneg) h.slope le_rfl zero_le_one le_rfl).2
    rw [h.slope_zero, sub_zero] at a
    rw [gain_curve h hr p hG hp, ← a, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · exact intervalIntegral.integral_congr fun s _ => by ring
    · exact h.bend_int.mul_continuousOn (fall_cont p).continuousOn
    · exact h.bend_int.const_mul _
  have t := toll_ge hr p hp hδ
  rw [e, e2] at w
  have m := mul_le_mul_of_nonneg_left w (mul_pos hβ q0).le
  have e3 : β * √r * (1 / 2 * (β / √r * (gain G p + δ * ser (up c) 1) + √r / β * ∫ s in (0:ℝ)..1, (fall p s + δ)⁻¹)) = 1 / 2 * (β ^ 2 * (gain G p + δ * ser (up c) 1) + (√r * √r) * ∫ s in (0:ℝ)..1, (fall p s + δ)⁻¹) := by
    field_simp
  rw [e3, qq] at m
  linarith
end GaussianCenters
#print axioms GaussianCenters.width_path
