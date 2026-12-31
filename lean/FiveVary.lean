import FiveMinim
/-! **The variational inequality** of the optimal profile. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {c : ℕ → ℝ} {P : ℝ → ℝ}

/-- Continuous nonincreasing concave nonnegative functions; they may vanish. -/
structure Weak (b : ℝ → ℝ) : Prop where
  cont : ContinuousOn b (Icc 0 1)
  anti : AntitoneOn b (Icc 0 1)
  conc : ConcaveOn ℝ (Icc 0 1) b
  nonneg : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ b s

theorem Adm.weak {b : ℝ → ℝ} (h : Adm b) : Weak b := ⟨h.cont, h.anti, h.conc, h.nonneg⟩

/-- The optimal profile. -/
structure Optimal (c : ℕ → ℝ) (P : ℝ → ℝ) : Prop extends Good P where
  least : energy c P = width c

/-- The first variation. -/
def force (c : ℕ → ℝ) (P : ℝ → ℝ) (s : ℝ) : ℝ := ser (up (up c)) s - ((P s) ^ 2)⁻¹

theorem mix_good (hP : Good P) {b : ℝ → ℝ} (hb : Weak b) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) : Good fun s => (1 - t) * P s + t * b s where
  cont := (continuousOn_const.mul hP.cont).add (continuousOn_const.mul hb.cont)
  anti := fun x hx y hy hxy => add_le_add (mul_le_mul_of_nonneg_left (hP.anti hx hy hxy) (by linarith)) (mul_le_mul_of_nonneg_left (hb.anti hx hy hxy) t0.le)
  conc := conc_of_tri (convex_Icc 0 1) fun x hx z hz y xy yz => by
    have a := mul_le_mul_of_nonneg_left (tri hP.conc hx hz xy.le yz.le) (show 0 ≤ 1 - t by linarith)
    have b := mul_le_mul_of_nonneg_left (tri hb.conc hx hz xy.le yz.le) t0.le
    linarith
  nonneg s hs := add_nonneg (mul_nonneg (by linarith) (hP.nonneg s hs)) (mul_nonneg t0.le (hb.nonneg s hs))
  pos s hs := add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hP.pos s hs)) (mul_nonneg t0.le (hb.nonneg s ⟨hs.1, hs.2.le⟩))
  recip := by
    have bd := hP.recip.const_mul (1 - t)⁻¹
    have io {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have p (s) (hs : s ∈ Ioo (0:ℝ) 1) : 0 < (1 - t) * P s + t * b s := add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hP.pos s ⟨hs.1.le, hs.2⟩)) (mul_nonneg t0.le (hb.nonneg s (io hs)))
    have m : ContinuousOn (fun s => ((1 - t) * P s + t * b s)⁻¹) (Ioo 0 1) := (((continuousOn_const.mul hP.cont).add (continuousOn_const.mul hb.cont)).mono Ioo_subset_Icc_self).inv₀ fun s hs => (p s hs).ne'
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at bd ⊢
    refine Integrable.mono' bd (m.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (inv_pos.mpr (p s hs)).le, ← mul_inv]
    exact inv_anti₀ (mul_pos (by linarith) (hP.pos s ⟨hs.1.le, hs.2⟩)) (le_add_of_nonneg_right (mul_nonneg t0.le (hb.nonneg s (io hs))))

namespace Optimal
variable (h : Curve c) (hP : Optimal c P)
include h hP

/-- The variation at a finite step. -/
theorem step {b : ℝ → ℝ} (hb : Weak b) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
    0 ≤ ∫ s in (0:ℝ)..1, (ser (up (up c)) s * (b s - P s) + (((1 - t) * P s + t * b s)⁻¹ - (P s)⁻¹) / t) := by
  have g := mix_good hP.toGood hb t0 t1
  have i1 := g.int h
  have i2 := hP.toGood.int h
  have k := width_le h g
  rw [← hP.least] at k
  unfold energy at k
  have e : ∫ s in (0:ℝ)..1, (ser (up (up c)) s * (b s - P s) + (((1 - t) * P s + t * b s)⁻¹ - (P s)⁻¹) / t) =
      (∫ s in (0:ℝ)..1, ((ser (up (up c)) s * ((1 - t) * P s + t * b s) + ((1 - t) * P s + t * b s)⁻¹) - (ser (up (up c)) s * P s + (P s)⁻¹))) / t := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun s _ => ?_
    generalize ((1 - t) * P s + t * b s)⁻¹ = X
    generalize (P s)⁻¹ = Y
    field_simp; ring
  rw [e, intervalIntegral.integral_sub i1 i2]
  exact div_nonneg (by linarith) t0.le

/-- **The reciprocal square is integrable**, with integral at most the integral of the second derivative. -/
theorem square : IntervalIntegrable (fun s => ((P s) ^ 2)⁻¹) volume 0 1 ∧ ∫ s in (0:ℝ)..1, ((P s) ^ 2)⁻¹ ≤ ser (up c) 1 := by
  have K : ∫ s in (0:ℝ)..1, ser (up (up c)) s = ser (up c) 1 := by
    rw [(ser_int (up_nonneg h.nonneg) h.slope le_rfl zero_le_one le_rfl).2, h.slope_zero, sub_zero]
  have t0 (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 2) := by positivity
  have t1 (n : ℕ) : 1 / ((n:ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have lt : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n:ℝ) + 1)) 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
    refine this.congr fun n => ?_
    push_cast; ring_nf
  -- raise the profile by a multiple of itself plus a constant
  have hb (n : ℕ) : Weak fun s => P s + 1 := ⟨hP.cont.add continuousOn_const, fun x hx y hy hxy => add_le_add (hP.anti hx hy hxy) le_rfl,
    hP.conc.add_const 1, fun s hs => add_nonneg (hP.nonneg s hs) zero_le_one⟩
  have io {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have form (t : ℝ) (t0 : 0 < t) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : ((P s)⁻¹ - ((1 - t) * P s + t * (P s + 1))⁻¹) / t = (P s * (P s + t))⁻¹ := by
    have p := hP.pos s (io hs)
    rw [show (1 - t) * P s + t * (P s + 1) = P s + t by ring]
    field_simp; ring
  refine unit_fatou (f := fun n s => ((P s)⁻¹ - ((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * (P s + 1))⁻¹) / (1 / ((n:ℝ) + 2))) (fun n => ?_) (fun n s hs => ?_) (fun n => ?_) (fun s hs => ?_)
  · exact (hP.recip.sub (mix_good hP.toGood (hb n) (t0 n) (t1 n)).recip).div_const _
  · rw [form _ (t0 n) s hs]
    have := hP.pos s (io hs); have := t0 n; positivity
  · have := hP.step h (hb n) (t0 n) (t1 n)
    have e : ∫ s in (0:ℝ)..1, (ser (up (up c)) s * (P s + 1 - P s) + (((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * (P s + 1))⁻¹ - (P s)⁻¹) / (1 / ((n:ℝ) + 2))) =
        ser (up c) 1 - ∫ s in (0:ℝ)..1, ((P s)⁻¹ - ((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * (P s + 1))⁻¹) / (1 / ((n:ℝ) + 2)) := by
      rw [← K, ← intervalIntegral.integral_sub h.bend_int ((hP.recip.sub (mix_good hP.toGood (hb n) (t0 n) (t1 n)).recip).div_const _)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    rw [e] at this
    linarith
  · have p := hP.pos s (io hs)
    have l : Tendsto (fun n : ℕ => (P s * (P s + 1 / ((n:ℝ) + 2)))⁻¹) atTop (𝓝 (P s * (P s + 0))⁻¹) := (tendsto_const_nhds.mul (tendsto_const_nhds.add lt)).inv₀ (by rw [add_zero]; positivity)
    rw [add_zero, ← sq] at l
    exact l.congr fun n => (form _ (t0 n) s hs).symm

theorem force_int : IntervalIntegrable (force c P) volume 0 1 := h.bend_int.sub (hP.square h).1

/-- **The variational inequality.** -/
theorem vary {b : ℝ → ℝ} (hb : Weak b) : 0 ≤ ∫ s in (0:ℝ)..1, force c P s * (b s - P s) := by
  have t0 (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 2) := by positivity
  have t1 (n : ℕ) : 1 / ((n:ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  have lt : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n:ℝ) + 1)) 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
    refine this.congr fun n => ?_
    push_cast; ring_nf
  have io {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
  have ic {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have cb := hb.cont.sub hP.cont
  set B := b 0 + P 0 with hB
  have bB {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : |b s - P s| ≤ B := by
    have a1 := hb.anti ⟨le_rfl, zero_le_one⟩ hs hs.1
    have a2 := hP.anti ⟨le_rfl, zero_le_one⟩ hs hs.1
    have a3 := hb.nonneg s hs
    have a4 := hP.nonneg s hs
    rw [abs_le]; constructor <;> linarith
  have ih : IntervalIntegrable (fun s => ser (up (up c)) s * (b s - P s)) volume 0 1 := h.bend_int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact cb)
  have form (t : ℝ) (t0 : 0 < t) (t1 : t ≤ 1 / 2) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : (((1 - t) * P s + t * b s)⁻¹ - (P s)⁻¹) / t = -((b s - P s) * (P s * ((1 - t) * P s + t * b s))⁻¹) := by
    have p := hP.pos s (io hs)
    have q := hb.nonneg s (ic hs)
    have : 0 < (1 - t) * P s + t * b s := add_pos_of_pos_of_nonneg (mul_pos (by linarith) p) (by positivity)
    field_simp; ring
  have lim : Tendsto (fun n : ℕ => ∫ s in (0:ℝ)..1, (ser (up (up c)) s * (b s - P s) + (((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * b s)⁻¹ - (P s)⁻¹) / (1 / ((n:ℝ) + 2)))) atTop
      (𝓝 (∫ s in (0:ℝ)..1, force c P s * (b s - P s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => |ser (up (up c)) s * (b s - P s)| + B * (2 * ((P s) ^ 2)⁻¹)) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      (ih.abs.add (((hP.square h).1.const_mul 2).const_mul B)) ?_
    · have g := (mix_good hP.toGood hb (t0 n) ((t1 n).trans_lt (by norm_num))).recip
      exact (intervalIntegrable_iff.mp (ih.add ((g.sub hP.recip).div_const (1 / ((n:ℝ) + 2))))).aestronglyMeasurable
    · have := (ae_restrict_iff' measurableSet_uIoc).mp inner_ae
      filter_upwards [this] with s hs' hs
      have hs := hs' hs
      have p := hP.pos s (io hs)
      have q := hb.nonneg s (ic hs)
      rw [form _ (t0 n) (t1 n) s hs, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_neg, abs_mul]
      have l : P s ^ 2 / 2 ≤ P s * ((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * b s) := by
        have : P s / 2 ≤ (1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * b s := by nlinarith [mul_nonneg (t0 n).le q, t1 n]
        nlinarith
      have l' : (P s * ((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * b s))⁻¹ ≤ 2 * ((P s) ^ 2)⁻¹ := (inv_anti₀ (by positivity) l).trans_eq (by field_simp)
      have pos : 0 < P s * ((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * b s) := lt_of_lt_of_le (by positivity) l
      rw [abs_of_pos (inv_pos.mpr pos)]
      exact mul_le_mul (bB (ic hs)) l' (inv_pos.mpr pos).le ((abs_nonneg _).trans (bB (ic hs)))
    · have := (ae_restrict_iff' measurableSet_uIoc).mp inner_ae
      filter_upwards [this] with s hs' hs
      have hs := hs' hs
      have p := hP.pos s (io hs)
      have l : Tendsto (fun n : ℕ => -((b s - P s) * (P s * ((1 - 1 / ((n:ℝ) + 2)) * P s + 1 / ((n:ℝ) + 2) * b s))⁻¹)) atTop (𝓝 (-((b s - P s) * (P s * ((1 - 0) * P s + 0 * b s))⁻¹))) :=
        ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul (((tendsto_const_nhds.sub lt).mul_const _).add (lt.mul_const _))).inv₀ (by simp only [sub_zero, one_mul, zero_mul, add_zero]; positivity)))).neg
      have l2 := l.const_add (ser (up (up c)) s * (b s - P s))
      have e : ser (up (up c)) s * (b s - P s) + -((b s - P s) * (P s * ((1 - 0) * P s + 0 * b s))⁻¹) = force c P s * (b s - P s) := by
        rw [force, sub_zero, one_mul, zero_mul, add_zero, ← sq]; ring
      rw [e] at l2
      exact l2.congr fun n => by rw [form _ (t0 n) (t1 n) s hs]
  exact ge_of_tendsto' lim fun n => hP.step h hb (t0 n) ((t1 n).trans_lt (by norm_num))
end Optimal
end GaussianCenters
#print axioms GaussianCenters.Optimal.vary
