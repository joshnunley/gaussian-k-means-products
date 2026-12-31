import FiveWidth
import Mathlib.Analysis.Convex.Continuous
/-! **Concave profiles**: three point inequalities, closing at the right end, and gluing with a tangent. -/
open MeasureTheory Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- The three point form of concavity. -/
theorem tri {S : Set ℝ} {b : ℝ → ℝ} (h : ConcaveOn ℝ S b) {x y z : ℝ} (hx : x ∈ S) (hz : z ∈ S) (xy : x ≤ y) (yz : y ≤ z) : b x * (z - y) + b z * (y - x) ≤ b y * (z - x) := by
  rcases eq_or_lt_of_le (xy.trans yz) with e | l
  · have e1 : y = x := le_antisymm (e ▸ yz) xy
    subst e1; subst e; simp
  · have p : 0 < z - x := sub_pos.mpr l
    have := h.2 hx hz (div_nonneg (sub_nonneg.mpr yz) p.le) (div_nonneg (sub_nonneg.mpr xy) p.le) (show (z - y) / (z - x) + (y - x) / (z - x) = 1 by field_simp; ring)
    simp only [smul_eq_mul] at this
    rw [show (z - y) / (z - x) * x + (y - x) / (z - x) * z = y by field_simp; ring] at this
    have k := mul_le_mul_of_nonneg_right this p.le
    have e : ((z - y) / (z - x) * b x + (y - x) / (z - x) * b z) * (z - x) = b x * (z - y) + b z * (y - x) := by field_simp
    linarith

theorem conc_of_tri {S : Set ℝ} (hS : Convex ℝ S) {b : ℝ → ℝ} (h : ∀ x ∈ S, ∀ z ∈ S, ∀ y, x < y → y < z → b x * (z - y) + b z * (y - x) ≤ b y * (z - x)) : ConcaveOn ℝ S b := by
  refine concaveOn_of_slope_anti_adjacent hS fun {x y z} hx hz xy yz => ?_
  have := h x hx z hz y xy yz
  rw [div_le_div_iff₀ (sub_pos.mpr yz) (sub_pos.mpr xy)]
  nlinarith

/-- Concave nonincreasing positive functions before one. -/
structure Half (f : ℝ → ℝ) : Prop where
  anti : AntitoneOn f (Ico 0 1)
  conc : ConcaveOn ℝ (Ico 0 1) f
  pos : ∀ s ∈ Ico (0:ℝ) 1, 0 < f s

/-- The value at one is the limit from the left. -/
def close (f : ℝ → ℝ) (s : ℝ) : ℝ := if s < 1 then f s else sInf (f '' Ico 0 1)

theorem close_eq {f : ℝ → ℝ} {s : ℝ} (h : s < 1) : close f s = f s := if_pos h
theorem close_one (f : ℝ → ℝ) : close f 1 = sInf (f '' Ico 0 1) := if_neg (lt_irrefl _)

theorem Half.adm {f : ℝ → ℝ} (h : Half f) : Adm (close f) := by
  have ne : (f '' Ico 0 1).Nonempty := ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩
  have bd : BddBelow (f '' Ico 0 1) := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact (h.pos s hs).le⟩
  set L := sInf (f '' Ico 0 1) with hL
  have L0 : 0 ≤ L := le_csInf ne (by rintro _ ⟨s, hs, rfl⟩; exact (h.pos s hs).le)
  have Lf {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : L ≤ f s := csInf_le bd ⟨s, hs, rfl⟩
  have c1 : close f 1 = L := close_one f
  have anti : AntitoneOn (close f) (Icc 0 1) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hy.2 with e | l
    · subst e
      rcases eq_or_lt_of_le hx.2 with e' | l'
      · rw [e']
      · rw [c1, close_eq l']; exact Lf ⟨hx.1, l'⟩
    · rw [close_eq l, close_eq (hxy.trans_lt l)]
      exact h.anti ⟨hx.1, hxy.trans_lt l⟩ ⟨hy.1, l⟩ hxy
  have conc : ConcaveOn ℝ (Icc 0 1) (close f) := by
    refine conc_of_tri (convex_Icc 0 1) fun x hx z hz y xy yz => ?_
    have y1 : y < 1 := yz.trans_le hz.2
    have x1 := xy.trans y1
    rw [close_eq y1, close_eq x1]
    rcases eq_or_lt_of_le hz.2 with e | l
    · subst e
      rw [c1]
      have lim : Tendsto (fun u : ℝ => f y * (u - x) - f x * (u - y) - L * (y - x)) (𝓝[<] 1) (𝓝 (f y * (1 - x) - f x * (1 - y) - L * (y - x))) :=
        (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
      have := ge_of_tendsto lim (b := 0) (by
        filter_upwards [Ioo_mem_nhdsLT y1] with u hu
        have u1 : u ∈ Ico (0:ℝ) 1 := ⟨hx.1.trans (xy.trans hu.1).le, hu.2⟩
        have t := tri h.conc ⟨hx.1, x1⟩ u1 xy.le hu.1.le
        have : L * (y - x) ≤ f u * (y - x) := mul_le_mul_of_nonneg_right (Lf u1) (by linarith)
        linarith)
      linarith
    · rw [close_eq l]
      exact tri h.conc ⟨hx.1, x1⟩ ⟨hz.1, l⟩ xy.le yz.le
  refine ⟨?_, anti, conc, fun s hs => ?_, fun s hs => by rw [close_eq hs.2]; exact h.pos s hs⟩
  · intro s hs
    rcases eq_or_lt_of_le hs.1 with e | l
    · -- the left end
      subst e
      have lo : Tendsto (fun u : ℝ => close f 0 * (1 - u) + close f 1 * u) (𝓝[Icc 0 1] 0) (𝓝 (close f 0)) := by
        have : Tendsto (fun u : ℝ => close f 0 * (1 - u) + close f 1 * u) (𝓝 0) (𝓝 (close f 0 * (1 - 0) + close f 1 * 0)) := Continuous.tendsto (by fun_prop) 0
        rw [sub_zero, mul_one, mul_zero, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have := tri conc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hu.1 hu.2
        linarith
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact anti ⟨le_rfl, zero_le_one⟩ hu hu.1
    · rcases eq_or_lt_of_le hs.2 with e | l'
      · -- the right end
        subst e
        refine Metric.tendsto_nhds.mpr fun ε hε => ?_
        obtain ⟨_, ⟨u, hu, rfl⟩, lu⟩ := exists_lt_of_csInf_lt ne (show L < L + ε by linarith)
        have n : ∀ᶠ v in 𝓝[Icc 0 1] (1:ℝ), u < v := (lt_mem_nhds hu.2).filter_mono nhdsWithin_le_nhds
        filter_upwards [n, self_mem_nhdsWithin] with v hv hv'
        have a := anti ⟨hu.1, hu.2.le⟩ hv' hv.le
        have b := anti hv' ⟨zero_le_one, le_rfl⟩ hv'.2
        rw [close_eq hu.2] at a
        rw [c1] at b ⊢
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      · have i : s ∈ interior (Icc (0:ℝ) 1) := by rw [interior_Icc]; exact ⟨l, l'⟩
        exact ((conc.continuousOn_interior).continuousAt (isOpen_interior.mem_nhds i)).continuousWithinAt
  · rcases eq_or_lt_of_le hs.2 with e | l
    · rw [e, c1]; exact L0
    · rw [close_eq l]; exact (h.pos s ⟨hs.1, l⟩).le

/-- An admissible curve lies above its chord to the end point. -/
theorem Adm.chord {b : ℝ → ℝ} (h : Adm b) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : b 0 * (1 - s) ≤ b s := by
  have := tri h.conc ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hs.1 hs.2
  nlinarith [mul_nonneg (h.nonneg 1 ⟨zero_le_one, le_rfl⟩) hs.1]
end GaussianCenters
#print axioms GaussianCenters.Half.adm
