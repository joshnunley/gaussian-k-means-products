import FiveStart
/-! **Variations by broken lines**: the double integral of the force is nonpositive, and an affine initial part of the optimal profile
extends as long as this double integral is negative. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {c : ℕ → ℝ} {P : ℝ → ℝ}

/-- A tangent of a concave profile at an interior point. -/
theorem Weak.support {b : ℝ → ℝ} (h : Weak b) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : ∃ κ, 0 ≤ κ ∧ ∀ s ∈ Icc (0:ℝ) 1, b s ≤ b q + κ * (q - s) := by
  have q0 : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  set S := (fun s => (b q - b s) / (s - q)) '' Ioc q 1 with hS
  have ne : S.Nonempty := ⟨_, 1, ⟨hq.2, le_rfl⟩, rfl⟩
  have low {s : ℝ} (hs : s ∈ Ico 0 q) : ∀ x ∈ S, (b s - b q) / (q - s) ≤ x := by
    rintro _ ⟨t, ht, rfl⟩
    have := tri h.conc (x := s) (y := q) (z := t) ⟨hs.1, hs.2.le.trans q0.2⟩ ⟨q0.1.trans ht.1.le, ht.2⟩ hs.2.le ht.1.le
    simp only
    rw [div_le_div_iff₀ (sub_pos.mpr hs.2) (sub_pos.mpr ht.1)]
    nlinarith
  have z : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨t, ht, rfl⟩
    exact div_nonneg (sub_nonneg.mpr (h.anti q0 ⟨q0.1.trans ht.1.le, ht.2⟩ ht.1.le)) (sub_pos.mpr ht.1).le
  refine ⟨sInf S, le_csInf ne z, fun s hs => ?_⟩
  rcases lt_trichotomy s q with l | e | l
  · have := le_csInf ne (low ⟨hs.1, l⟩)
    rw [div_le_iff₀ (sub_pos.mpr l)] at this
    linarith
  · rw [e]; simp
  · have := csInf_le ⟨0, z⟩ (⟨s, ⟨l, hs.2⟩, rfl⟩ : (b q - b s) / (s - q) ∈ S)
    rw [le_div_iff₀ (sub_pos.mpr l)] at this
    linarith

/-- The profile replaced by its tangent before a point. -/
def bent (b : ℝ → ℝ) (q κ s : ℝ) : ℝ := if s ≤ q then b q + κ * (q - s) else b s

theorem Weak.bent {b : ℝ → ℝ} (h : Weak b) {q κ : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (κ0 : 0 ≤ κ) (t : ∀ s ∈ Icc (0:ℝ) 1, b s ≤ b q + κ * (q - s)) : Weak (bent b q κ) := by
  have q0 : q ∈ Icc (0:ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  refine ⟨?_, fun x hx y hy hxy => ?_, conc_of_tri (convex_Icc 0 1) fun x hx z hz y xy yz => ?_, fun s hs => ?_⟩
  · refine ContinuousOn.if ?_ ?_ ?_
    · intro s hs
      have : s = q := by have := hs.2; rw [show {s | s ≤ q} = Iic q from rfl, frontier_Iic] at this; exact this
      rw [this]; simp
    · fun_prop
    · exact h.cont.mono inter_subset_left
  · unfold GaussianCenters.bent
    split_ifs with a b' b'
    · have := mul_le_mul_of_nonneg_left hxy κ0; linarith
    · linarith
    · have := h.anti q0 hy (not_le.mp a).le; have := mul_nonneg κ0 (sub_nonneg.mpr b'); linarith
    · exact h.anti hx hy hxy
  · have hy : y ∈ Icc (0:ℝ) 1 := ⟨hx.1.trans xy.le, yz.le.trans hz.2⟩
    unfold GaussianCenters.bent
    by_cases yq : y ≤ q
    · rw [if_pos yq, if_pos (xy.le.trans yq)]
      split_ifs with zq
      · apply le_of_eq; ring
      · have := mul_le_mul_of_nonneg_right (t z hz) (sub_nonneg.mpr xy.le)
        nlinarith
    · have yq' := not_le.mp yq
      rw [if_neg yq, if_neg (not_le.mpr (yq'.trans yz))]
      split_ifs with xq
      · have a := tri h.conc q0 hz yq'.le yz.le
        have b1 := mul_le_mul_of_nonneg_right (t z hz) (sub_nonneg.mpr xq)
        -- the slope beyond `q` is at most `-κ`
        have p : 0 < z - q := by linarith
        have u : (b q + κ * (q - x)) * (z - y) + b z * (y - x) ≤ (b q * (z - y) + b z * (y - q)) + (q - x) * (κ * (z - y) + b z) := by apply le_of_eq; ring
        have v : (z - y) * (κ * (z - q) - (b q - b z)) ≤ 0 → (q - x) * (κ * (z - y) + b z) * (z - q) ≤ (q - x) * b y * (z - q) := by
          intro v
          have w : (κ * (z - y) + b z) * (z - q) ≤ b y * (z - q) := by nlinarith
          have := mul_le_mul_of_nonneg_left w (sub_nonneg.mpr xq)
          linarith
        have k : κ * (z - q) - (b q - b z) ≤ 0 := by have := t z hz; linarith
        have v' := v (mul_nonpos_of_nonneg_of_nonpos (by linarith) k)
        have v'' := le_of_mul_le_mul_right v' p
        linarith
      · exact tri h.conc hx hz xy.le yz.le
  · unfold GaussianCenters.bent
    split_ifs with a
    · have := h.nonneg q q0; have := mul_nonneg κ0 (sub_nonneg.mpr a); linarith
    · exact h.nonneg s hs

namespace Optimal

/-- The integral and the double integral of the force. -/
def one (c : ℕ → ℝ) (P : ℝ → ℝ) (q : ℝ) : ℝ := ∫ s in (0:ℝ)..q, force c P s
def two (c : ℕ → ℝ) (P : ℝ → ℝ) (q : ℝ) : ℝ := ∫ s in (0:ℝ)..q, force c P s * (q - s)

variable (h : Curve c) (hP : Optimal c P)
include h hP

theorem force_sub {u v : ℝ} (hu : 0 ≤ u) (uv : u ≤ v) (hv : v ≤ 1) : IntervalIntegrable (force c P) volume u v :=
  (hP.force_int h).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le uv]; exact Icc_subset_Icc hu hv)

/-- **The double integral of the force is nonpositive** if the profile falls at a positive rate. -/
theorem two_nonpos {ε : ℝ} (hε : 0 < ε) (fall : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y → ε * (y - x) ≤ P x - P y) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : two c P q ≤ 0 := by
  have wk : Weak fun s => P s - ε * max (q - s) 0 := by
    refine ⟨hP.cont.sub (by fun_prop), fun x hx y hy hxy => ?_, conc_of_tri (convex_Icc 0 1) fun x hx z hz y xy yz => ?_, fun s hs => ?_⟩
    · have a := fall x hx y hy hxy
      have b : max (q - x) 0 ≤ max (q - y) 0 + (y - x) := max_le (by linarith [le_max_left (q - y) 0]) (by linarith [le_max_right (q - y) 0])
      have := mul_le_mul_of_nonneg_left b hε.le
      linarith
    · have a := tri hP.conc hx hz xy.le yz.le
      have b : max (q - y) 0 * (z - x) ≤ max (q - x) 0 * (z - y) + max (q - z) 0 * (y - x) := by
        have x1 := mul_le_mul_of_nonneg_right (le_max_left (q - x) 0) (sub_nonneg.mpr yz.le)
        have x2 := mul_le_mul_of_nonneg_right (le_max_right (q - x) 0) (sub_nonneg.mpr yz.le)
        have z1 := mul_le_mul_of_nonneg_right (le_max_left (q - z) 0) (sub_nonneg.mpr xy.le)
        have z2 := mul_le_mul_of_nonneg_right (le_max_right (q - z) 0) (sub_nonneg.mpr xy.le)
        rcases max_cases (q - y) 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
      have := mul_le_mul_of_nonneg_left b hε.le
      linarith
    · have a := fall s hs 1 ⟨zero_le_one, le_rfl⟩ hs.2
      have b : max (q - s) 0 ≤ 1 - s := max_le (by linarith [hq.2]) (by linarith [hs.2])
      have := mul_le_mul_of_nonneg_left b hε.le
      have := hP.nonneg 1 ⟨zero_le_one, le_rfl⟩
      linarith
  have v := hP.vary h wk
  have i : IntervalIntegrable (fun s => force c P s * max (q - s) 0) volume 0 1 := (hP.force_int h).mul_continuousOn (by fun_prop)
  have k : ∫ s in (0:ℝ)..1, force c P s * (P s - ε * max (q - s) 0 - P s) = -ε * ∫ s in (0:ℝ)..1, force c P s * max (q - s) 0 := by
    rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ => by ring
  have m1 := i.mono_set (show uIcc 0 q ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le hq.1]; exact Icc_subset_Icc_right hq.2)
  have m2 := i.mono_set (show uIcc q 1 ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le hq.2]; exact Icc_subset_Icc_left hq.1)
  have z : ∫ s in q..1, force c P s * max (q - s) 0 = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => by
      rw [uIcc_of_le hq.2] at hs
      simp only [max_eq_right (sub_nonpos.mpr hs.1), mul_zero], intervalIntegral.integral_zero]
  have w : ∫ s in (0:ℝ)..q, force c P s * max (q - s) 0 = two c P q := intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le hq.1] at hs
    simp only [max_eq_left (sub_nonneg.mpr hs.2)]
  rw [k, ← intervalIntegral.integral_add_adjacent_intervals m1 m2, z, w, add_zero] at v
  nlinarith

/-- The variation towards a tangent. -/
theorem bent_vary {q κ : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (κ0 : 0 ≤ κ) (t : ∀ s ∈ Icc (0:ℝ) 1, P s ≤ P q + κ * (q - s)) :
    0 ≤ ∫ s in (0:ℝ)..q, force c P s * (P q + κ * (q - s) - P s) := by
  have wk := hP.toAdm.weak.bent hq κ0 t
  have v := hP.vary h wk
  have i : IntervalIntegrable (fun s => force c P s * (bent P q κ s - P s)) volume 0 1 := (hP.force_int h).mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact wk.cont.sub hP.cont)
  have m1 := i.mono_set (show uIcc 0 q ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le hq.1.le]; exact Icc_subset_Icc_right hq.2.le)
  have m2 := i.mono_set (show uIcc q 1 ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le hq.2.le]; exact Icc_subset_Icc_left hq.1.le)
  have z : ∫ s in q..1, force c P s * (bent P q κ s - P s) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le hq.2.le] at hs
    simp only [bent]
    split_ifs with a
    · rw [le_antisymm a hs.1]; ring
    · ring
  have w : ∫ s in (0:ℝ)..q, force c P s * (bent P q κ s - P s) = ∫ s in (0:ℝ)..q, force c P s * (P q + κ * (q - s) - P s) := intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le hq.1.le] at hs
    simp only [bent, if_pos hs.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals m1 m2, z, w, add_zero] at v
  exact v

theorem force_bound {u v : ℝ} (hu : 0 < u) (hv : v < 1) : ∃ M, 0 ≤ M ∧ ∀ s ∈ Icc u v, |force c P s| ≤ M := by
  have c1 : ContinuousOn (force c P) (Icc u v) := fun s hs => (hP.force_cont h ⟨hu.trans_le hs.1, hs.2.trans_lt hv⟩).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  exact ⟨max M 0, le_max_right _ _, fun s hs => (hM s hs).trans (le_max_left _ _)⟩

/-- **An affine initial part extends while the double integral is negative.** -/
theorem extend {m q₁ : ℝ} (h1 : q₁ ∈ Ioo (0:ℝ) 1) (line : ∀ s ∈ Icc 0 q₁, P s = P 0 * (1 - m * s)) (below : ∀ s ∈ Ioc q₁ 1, P s < P 0 * (1 - m * s)) : 0 ≤ two c P q₁ := by
  by_contra neg
  have G := not_le.mp neg
  set p := P 0 * m with hp
  have line' (s) (hs : s ∈ Icc 0 q₁) : P s = P 0 - p * s := by rw [line s hs]; ring
  have below' (s) (hs : s ∈ Ioc q₁ 1) : P s < P 0 - p * s := (below s hs).trans_eq (by ring)
  obtain ⟨M, M0, hM⟩ := hP.force_bound h h1.1 (show (q₁ + 1) / 2 < 1 by linarith [h1.2])
  -- choose the point
  have lim : Tendsto (fun q : ℝ => two c P q₁ + (q - q₁) * |one c P q₁| + M * (q - q₁) ^ 2) (𝓝[>] q₁) (𝓝 (two c P q₁ + (q₁ - q₁) * |one c P q₁| + M * (q₁ - q₁) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) q₁).mono_left nhdsWithin_le_nhds
  have ev := lim.eventually_lt_const (show two c P q₁ + (q₁ - q₁) * |one c P q₁| + M * (q₁ - q₁) ^ 2 < 0 by simpa using G)
  obtain ⟨q, sm, hq⟩ := (ev.and (Ioo_mem_nhdsGT (show q₁ < (q₁ + 1) / 2 by linarith [h1.2]))).exists
  have q1 : q < 1 := by linarith [hq.2, h1.2]
  have qq : q ∈ Ioo (0:ℝ) 1 := ⟨h1.1.trans hq.1, q1⟩
  obtain ⟨κ, κ0, t⟩ := hP.toAdm.weak.support qq
  have v := hP.bent_vary h qq κ0 t
  have i : IntervalIntegrable (fun s => force c P s * (P q + κ * (q - s) - P s)) volume 0 1 := (hP.force_int h).mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact ContinuousOn.sub (by fun_prop) hP.cont)
  have m1 := i.mono_set (show uIcc 0 q₁ ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le h1.1.le]; exact Icc_subset_Icc_right h1.2.le)
  have m2 := i.mono_set (show uIcc q₁ q ⊆ uIcc 0 1 by rw [uIcc_of_le zero_le_one, uIcc_of_le hq.1.le]; exact Icc_subset_Icc h1.1.le q1.le)
  have d : 0 < q - q₁ := sub_pos.mpr hq.1
  have Pq := below' q ⟨hq.1, q1.le⟩
  have Pq₁ := line' q₁ ⟨h1.1.le, le_rfl⟩
  have w1 := t q₁ ⟨h1.1.le, h1.2.le⟩
  set Z := κ - p with hZ
  have Z0 : 0 < Z := by
    by_contra nz
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp nz) d.le
    rw [hZ] at this; nlinarith
  set w := P q + κ * (q - q₁) - P q₁ with hw
  have w0 : 0 ≤ w := by linarith
  have wZ : w ≤ Z * (q - q₁) := by rw [hw, hZ, Pq₁]; nlinarith
  have e1 : ∫ s in (0:ℝ)..q₁, force c P s * (P q + κ * (q - s) - P s) = w * one c P q₁ + Z * two c P q₁ := by
    have j1 := hP.force_sub h le_rfl h1.1.le h1.2.le
    have j2 : IntervalIntegrable (fun s => force c P s * (q₁ - s)) volume 0 q₁ := j1.mul_continuousOn (by fun_prop)
    rw [one, two, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (j1.const_mul _) (j2.const_mul _)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le h1.1.le] at hs
    rw [hw, hZ, line' s hs, Pq₁]; ring
  have e2 : ∫ s in q₁..q, force c P s * (P q + κ * (q - s) - P s) ≤ M * (Z * (q - q₁)) * (q - q₁) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := q₁) (b := q) (f := fun s => force c P s * (P q + κ * (q - s) - P s)) (C := M * (Z * (q - q₁))) fun s hs => by
      rw [uIoc_of_le hq.1.le] at hs
      have s0 : s ∈ Icc (0:ℝ) 1 := ⟨h1.1.le.trans hs.1.le, hs.2.trans q1.le⟩
      have a := hM s ⟨hs.1.le, hs.2.trans hq.2.le⟩
      have b := t s s0
      have cc := tri hP.conc (x := q₁) (y := s) (z := q) ⟨h1.1.le, h1.2.le⟩ ⟨qq.1.le, q1.le⟩ hs.1.le hs.2
      have b' : P q + κ * (q - s) - P s ≤ Z * (q - q₁) := by
        refine le_trans ?_ wZ
        have : (P q + κ * (q - s) - P s) * (q - q₁) ≤ w * (q - q₁) := by
          have k : (P q + κ * (q - s) - P s) * (q - q₁) ≤ w * (q - s) := by rw [hw]; nlinarith
          exact k.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) w0)
        exact le_of_mul_le_mul_right this d
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ P q + κ * (q - s) - P s)]
      exact mul_le_mul a b' (by linarith) M0
    rw [abs_of_pos d] at this
    exact (le_abs_self _).trans this
  rw [← intervalIntegral.integral_add_adjacent_intervals m1 m2, e1] at v
  have f1 : w * one c P q₁ ≤ Z * (q - q₁) * |one c P q₁| := (mul_le_mul_of_nonneg_left (le_abs_self _) w0).trans (mul_le_mul_of_nonneg_right wZ (abs_nonneg _))
  have tot : 0 ≤ Z * (two c P q₁ + (q - q₁) * |one c P q₁| + M * (q - q₁) ^ 2) := by
    have : Z * (two c P q₁ + (q - q₁) * |one c P q₁| + M * (q - q₁) ^ 2) = Z * (q - q₁) * |one c P q₁| + Z * two c P q₁ + M * (Z * (q - q₁)) * (q - q₁) := by ring
    rw [this]; linarith
  exact absurd (mul_neg_of_pos_of_neg Z0 sm) (not_lt.mpr tot)
end Optimal
end GaussianCenters
#print axioms GaussianCenters.Optimal.extend
