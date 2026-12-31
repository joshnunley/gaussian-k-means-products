import FiveVary
/-! **The start of the optimal profile**: if it is not below `1/√h₀`, the profile lies below the tangent of the inverse square root of the
second derivative, and the integral of its reciprocal square is large. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {c : ℕ → ℝ} {P : ℝ → ℝ}

/-- Positivity of an integral from an initial interval. -/
theorem unit_pos {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) (h0 : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ f s) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hp : ∀ s ∈ Ioo 0 ε, 0 < f s) : 0 < ∫ s in (0:ℝ)..1, f s := by
  have sub : uIcc 0 ε ⊆ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one, uIcc_of_le hε.le]; exact Icc_subset_Icc_right h1
  refine (intervalIntegral.intervalIntegral_pos_of_pos_on (hf.mono_set sub) hp hε).trans_le ?_
  refine intervalIntegral.integral_mono_interval le_rfl hε.le h1 ?_ hf
  have := inner_ae
  rw [uIoc_of_le zero_le_one] at this
  exact this.mono h0

/-- Truncated powers series from below. -/
theorem ser_ge {a : ℕ → ℝ} (h : ∀ i, 0 ≤ a i) (g : Grow a) {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (n : ℕ) : ∑ i ∈ Finset.range n, a i * s ^ i ≤ ser a s :=
  (g.summable (by rwa [abs_of_nonneg h0])).sum_le_tsum _ fun i _ => mul_nonneg (h i) (pow_nonneg h0 i)

/-- The normalized third derivative at zero. -/
def lean3 (c : ℕ → ℝ) : ℝ := up (up c) 1 / (2 * up (up c) 0)

namespace Curve
variable (h : Curve c)
include h

theorem bend_grow : Grow (up (up c)) := (Grow.of_summable h.slope).up

theorem bend_zero : ser (up (up c)) 0 = up (up c) 0 := ser_zero _

theorem bend_ge {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : up (up c) 0 + up (up c) 1 * s ≤ ser (up (up c)) s := by
  have := ser_ge (up_nonneg (up_nonneg h.nonneg)) h.bend_grow h0 h1 2
  simpa [Finset.sum_range_succ] using this

theorem bend_cont {s : ℝ} (hs : |s| < 1) : ContinuousAt (ser (up (up c))) s := (ser_deriv h.bend_grow hs).continuousAt
end Curve

namespace Optimal
variable (h : Curve c) (hP : Optimal c P)
include h hP

theorem force_cont {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : ContinuousAt (force c P) s := by
  have a : ContinuousAt P s := (hP.cont s ⟨hs.1.le, hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2)
  exact (h.bend_cont (by rw [abs_of_pos hs.1]; exact hs.2)).sub ((a.pow 2).inv₀ (pow_ne_zero 2 (hP.pos s ⟨hs.1.le, hs.2⟩).ne'))

/-- **The force is nonpositive somewhere near zero** when the profile starts at or above `1/√h₀`. -/
theorem touch (h1 : 0 < up (up c) 1) (big : 1 ≤ up (up c) 0 * P 0 ^ 2) {ε : ℝ} (hε : 0 < ε) (ε1 : ε ≤ 1) : ∃ s ∈ Ioo 0 ε, force c P s ≤ 0 := by
  by_contra no
  push Not at no
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have P0 : 0 < P 0 := hP.pos 0 ⟨le_rfl, one_pos⟩
  have flat {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (e : P s = P 0) : 0 < force c P s := by
    have a := h.bend_ge hs.1.le hs.2
    have b : (P 0 ^ 2)⁻¹ ≤ up (up c) 0 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; exact big
    have := mul_pos h1 hs.1
    rw [force, e]; linarith
  set S := {s ∈ Icc (0:ℝ) 1 | P s = P 0} with hS
  have clS : IsClosed S := by
    have := hP.cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := P 0))
    exact this
  have neS : S.Nonempty := ⟨0, zero, rfl⟩
  have bdS : BddAbove S := ⟨1, fun s hs => hs.1.2⟩
  set u := sSup S with hu
  have uS : u ∈ S := clS.csSup_mem neS bdS
  have fl {s : ℝ} (h0 : 0 ≤ s) (hs : s ≤ u) : P s = P 0 := le_antisymm (hP.anti zero ⟨h0, hs.trans uS.1.2⟩ h0) (by
    rw [← uS.2]; exact hP.anti ⟨h0, hs.trans uS.1.2⟩ uS.1 hs)
  rcases eq_or_lt_of_le uS.1.2 with e | l
  · -- a constant profile
    have v := hP.vary h (b := fun _ => 0) ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl, concaveOn_const 0 (convex_Icc 0 1), fun _ _ => le_rfl⟩
    have i : IntervalIntegrable (fun s => force c P s * P s) volume 0 1 := (hP.force_int h).mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hP.cont)
    have p := unit_pos i (fun s hs => (mul_pos (flat hs (fl hs.1.le (by rw [e]; exact hs.2.le))) (hP.pos s ⟨hs.1.le, hs.2⟩)).le) one_pos le_rfl fun s hs =>
      mul_pos (flat hs (fl hs.1.le (by rw [e]; exact hs.2.le))) (hP.pos s ⟨hs.1.le, hs.2⟩)
    have k : ∫ s in (0:ℝ)..1, force c P s * (0 - P s) = -∫ s in (0:ℝ)..1, force c P s * P s := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ => by ring
    rw [k] at v; linarith
  · obtain ⟨u', hu', u1, pos⟩ : ∃ u' > u, u' ≤ 1 ∧ ∀ s ∈ Ioo 0 u', 0 < force c P s := by
      rcases eq_or_lt_of_le uS.1.1 with e | p
      · exact ⟨ε, by rw [← e]; exact hε, ε1, no⟩
      · have io : u ∈ Ioo (0:ℝ) 1 := ⟨p, l⟩
        have ev := ((hP.force_cont h io).eventually_const_lt (flat io uS.2)).and (gt_mem_nhds l)
        obtain ⟨δ, hδ, k⟩ := Metric.eventually_nhds_iff.mp ev
        have kk : ∀ s ∈ Ico u (u + δ), 0 < force c P s ∧ s < 1 := fun s hs => k (by rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2])
        refine ⟨min (u + δ) 1, lt_min (by linarith) l, min_le_right _ _, fun s hs => ?_⟩
        rcases le_total s u with a | a
        · exact flat ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩ (fl hs.1.le a)
        · exact (kk s ⟨a, hs.2.trans_le (min_le_left _ _)⟩).1
    set q := (u + u') / 2 with hq
    have uq : u < q := by linarith
    have qu : q < u' := by linarith
    have q0 : q ∈ Icc (0:ℝ) 1 := ⟨uS.1.1.trans uq.le, qu.le.trans u1⟩
    have Pq : P q < P 0 := lt_of_le_of_ne (hP.anti zero q0 q0.1) fun e => absurd (le_csSup bdS ⟨q0, e⟩) (not_le.mpr uq)
    have wk : Weak fun s => min (P s) (P q) := ⟨ContinuousOn.inf hP.cont continuousOn_const, fun x hx y hy hxy => min_le_min (hP.anti hx hy hxy) le_rfl,
      hP.conc.inf (concaveOn_const _ (convex_Icc 0 1)), fun s hs => le_min (hP.nonneg s hs) (hP.nonneg q q0)⟩
    have v := hP.vary h wk
    have cg : ContinuousOn (fun s => P s - min (P s) (P q)) (uIcc 0 1) := by rw [uIcc_of_le zero_le_one]; exact hP.cont.sub wk.cont
    have i : IntervalIntegrable (fun s => force c P s * (P s - min (P s) (P q))) volume 0 1 := (hP.force_int h).mul_continuousOn cg
    have k : ∫ s in (0:ℝ)..1, force c P s * (min (P s) (P q) - P s) = -∫ s in (0:ℝ)..1, force c P s * (P s - min (P s) (P q)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ => by ring
    have qp : 0 < q := uS.1.1.trans_lt uq
    -- the profile is above its value at `q` near zero
    have near : ∃ ε' > 0, ε' ≤ q ∧ ∀ s ∈ Ioo 0 ε', P q < P s := by
      have t : ∀ᶠ s in 𝓝[Icc 0 1] (0:ℝ), P q < P s := (hP.cont 0 zero).eventually_const_lt Pq
      obtain ⟨δ, hδ, k⟩ := Metric.mem_nhdsWithin_iff.mp t
      refine ⟨min δ q, lt_min hδ qp, min_le_right _ _, fun s hs => k ⟨?_, hs.1.le, (hs.2.trans_le (min_le_right _ _)).le.trans q0.2⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_le (min_le_left _ _)
    obtain ⟨ε', e0, e1, ne⟩ := near
    have p := unit_pos i (fun s hs => by
      rcases lt_or_ge s u' with a | a
      · exact mul_nonneg (pos s ⟨hs.1, a⟩).le (sub_nonneg.mpr (min_le_left _ _))
      · rw [min_eq_left (hP.anti q0 ⟨hs.1.le, hs.2.le⟩ (qu.le.trans a)), sub_self, mul_zero]) e0 (e1.trans q0.2) fun s hs => by
      refine mul_pos (pos s ⟨hs.1, hs.2.trans (e1.trans_lt qu)⟩) ?_
      rw [min_eq_right (ne s hs).le]; linarith [ne s hs]
    rw [k] at v; linarith

/-- **The start is at most `1/√h₀`, and at equality the profile lies below a tangent.** -/
theorem tangent (h0 : 0 < up (up c) 0) (h1 : 0 < up (up c) 1) (big : 1 ≤ up (up c) 0 * P 0 ^ 2) :
    up (up c) 0 * P 0 ^ 2 = 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, P s ≤ P 0 * (1 - lean3 c * s) := by
  have zero : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have P0 : 0 < P 0 := hP.pos 0 ⟨le_rfl, one_pos⟩
  set α := lean3 c with hα
  have α0 : 0 < α := div_pos h1 (by positivity)
  have eα : up (up c) 1 = 2 * α * up (up c) 0 := by rw [hα, lean3]; field_simp
  -- near zero the squared profile is below the reciprocal of the second derivative
  have sm (ε : ℝ) (hε : 0 < ε) : ∃ s, 0 < s ∧ s < ε ∧ s < 1 ∧ P s ^ 2 * (up (up c) 0 * (1 + 2 * α * s)) ≤ 1 := by
    obtain ⟨s, hs, f⟩ := hP.touch h h1 big (lt_min hε one_pos) (min_le_right _ _)
    have s1 := hs.2.trans_le (min_le_right _ _)
    refine ⟨s, hs.1, hs.2.trans_le (min_le_left _ _), s1, ?_⟩
    have a := h.bend_ge hs.1.le s1
    have p := hP.pos s ⟨hs.1.le, s1⟩
    have b : ser (up (up c)) s ≤ (P s ^ 2)⁻¹ := by rw [force] at f; linarith
    have : up (up c) 0 * (1 + 2 * α * s) ≤ (P s ^ 2)⁻¹ := by rw [eα] at a; linarith
    calc _ ≤ P s ^ 2 * (P s ^ 2)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have one : up (up c) 0 * P 0 ^ 2 = 1 := by
    refine le_antisymm ?_ big
    by_contra d
    have t : ∀ᶠ s in 𝓝[Icc 0 1] (0:ℝ), 1 < up (up c) 0 * P s ^ 2 := (((hP.cont 0 zero).pow 2).const_mul _).eventually_const_lt (not_le.mp d)
    obtain ⟨δ, hδ, k⟩ := Metric.mem_nhdsWithin_iff.mp t
    obtain ⟨s, s0, sδ, s1, l⟩ := sm δ hδ
    have : 1 < up (up c) 0 * P s ^ 2 := k ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos s0]; exact sδ, s0.le, s1.le⟩
    have : 0 ≤ P s ^ 2 * up (up c) 0 * (2 * α * s) := by positivity
    linarith
  refine ⟨one, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.1 with e | s0
  · rw [← e]; simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨t, t0, tε, t1, l⟩ := sm (min s (ε / (P 0 * (2 * α ^ 2)))) (lt_min s0 (by positivity))
  have ts := tε.trans_le (min_le_left _ _)
  have tε' := tε.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at tε'
  have pt := hP.pos t ⟨t0.le, t1⟩
  -- the root of the bound
  have root : P t ≤ P 0 * (1 - α * t + 2 * (α * t) ^ 2) := by
    set y := α * t with hy
    have y0 : 0 < y := by positivity
    have q : 0 < 1 - y + 2 * y ^ 2 := by nlinarith [sq_nonneg (y - 1 / 4)]
    have k : P t ^ 2 * (1 + 2 * y) ≤ P 0 ^ 2 := by
      have : P t ^ 2 * (1 + 2 * y) * up (up c) 0 ≤ P 0 ^ 2 * up (up c) 0 := by rw [mul_comm (P 0 ^ 2), one]; calc _ = P t ^ 2 * (up (up c) 0 * (1 + 2 * α * t)) := by rw [hy]; ring
                                                                                                             _ ≤ 1 := l
      exact le_of_mul_le_mul_right this h0
    have g : 1 ≤ (1 - y + 2 * y ^ 2) ^ 2 * (1 + 2 * y) := by
      have e : (1 - y + 2 * y ^ 2) ^ 2 * (1 + 2 * y) = 1 + y ^ 2 * (1 - 4 * y ^ 2 + 8 * y ^ 3 + 6 * y) := by ring
      have : 0 ≤ 1 - 4 * y ^ 2 + 8 * y ^ 3 + 6 * y := by nlinarith [mul_nonneg y0.le (sq_nonneg (y - 1 / 4))]
      rw [e]; nlinarith [mul_nonneg (sq_nonneg y) this]
    refine le_of_sq_le_sq ?_ (by positivity)
    have k2 : P t ^ 2 * (1 + 2 * y) ≤ (P 0 * (1 - y + 2 * y ^ 2)) ^ 2 * (1 + 2 * y) := by
      calc _ ≤ P 0 ^ 2 := k
        _ = P 0 ^ 2 * 1 := (mul_one _).symm
        _ ≤ P 0 ^ 2 * ((1 - y + 2 * y ^ 2) ^ 2 * (1 + 2 * y)) := mul_le_mul_of_nonneg_left g (sq_nonneg _)
        _ = _ := by ring
    exact le_of_mul_le_mul_right k2 (by positivity)
  have c3 := tri hP.conc zero hs t0.le ts.le
  rw [sub_zero, sub_zero] at c3
  have c4 : P s * t ≤ (P 0 * (1 - α * s) + ε) * t := by
    have a := mul_le_mul_of_nonneg_right root s0.le
    have b : P 0 * (2 * (α * t) ^ 2) * s ≤ ε * t := by
      have : P 0 * (2 * (α * t) ^ 2) * s = (t * (P 0 * (2 * α ^ 2))) * (t * s) := by ring
      rw [this]
      have u : t * s ≤ t := by nlinarith [hs.2]
      calc _ ≤ ε * (t * s) := mul_le_mul_of_nonneg_right tε'.le (by positivity)
        _ ≤ ε * t := mul_le_mul_of_nonneg_left u hε.le
    nlinarith
  exact le_of_mul_le_mul_right c4 t0

theorem ray_integral {m t : ℝ} (t0 : 0 ≤ t) (ht : m * t < 1) (m0 : 0 ≤ m) : IntervalIntegrable (fun s => ((1 - m * s) ^ 2)⁻¹) volume 0 t ∧ ∫ s in (0:ℝ)..t, ((1 - m * s) ^ 2)⁻¹ = t / (1 - m * t) := by
  have p (s) (hs : s ∈ uIcc 0 t) : 0 < 1 - m * s := by
    rw [uIcc_of_le t0] at hs
    have := mul_le_mul_of_nonneg_left hs.2 m0
    linarith
  have i : IntervalIntegrable (fun s => ((1 - m * s) ^ 2)⁻¹) volume 0 t := ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun s hs => pow_ne_zero 2 (p s hs).ne')
  refine ⟨i, ?_⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => s / (1 - m * s)) (f' := fun s => ((1 - m * s) ^ 2)⁻¹) (fun s hs => by
    have d := (hasDerivAt_id s).div (((hasDerivAt_id s).const_mul m).const_sub 1) (p s hs).ne'
    refine d.congr_deriv ?_
    have := (p s hs).ne'
    simp only [id]
    field_simp; ring) i
  rw [this]; simp

/-- The initial part of the reciprocal square. -/
theorem square_part {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : ∫ s in (0:ℝ)..t, ((P s) ^ 2)⁻¹ ≤ ser (up c) 1 := by
  obtain ⟨i, b⟩ := hP.square h
  exact (intervalIntegral.integral_mono_interval le_rfl t0 t1 (ae_of_all _ fun s => inv_nonneg.mpr (sq_nonneg _)) i).trans b

/-- **Many centers.** If `h₀ + α > 1`, the optimal profile starts strictly below `1/√h₀`. -/
theorem low_of_large (h0 : 0 < up (up c) 0) (h1 : 0 < up (up c) 1) (K : ser (up c) 1 ≤ 1) (large : 1 < up (up c) 0 + lean3 c) : up (up c) 0 * P 0 ^ 2 < 1 := by
  by_contra big
  obtain ⟨one, tan⟩ := hP.tangent h h0 h1 (not_lt.mp big)
  have P0 : 0 < P 0 := hP.pos 0 ⟨le_rfl, one_pos⟩
  set α := lean3 c with hα
  have α0 : 0 < α := div_pos h1 (by positivity)
  have part (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : (up (up c) 0 + α) * t ≤ 1 := by
    have pt := (hP.pos t ⟨ht.1.le, ht.2⟩).trans_le (tan t ⟨ht.1.le, ht.2.le⟩)
    have αt : α * t < 1 := by have := (pos_iff_pos_of_mul_pos pt).mp P0; linarith
    obtain ⟨i, v⟩ := ray_integral (P := P) (c := c) h hP ht.1.le αt α0.le
    have sub : uIcc 0 t ⊆ uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le
    have m := intervalIntegral.integral_mono_on ht.1.le (i.const_mul (up (up c) 0)) ((hP.square h).1.mono_set sub) fun s hs => by
      have s1 : s < 1 := hs.2.trans_lt ht.2
      have ps := hP.pos s ⟨hs.1, s1⟩
      have tn := tan s ⟨hs.1, s1.le⟩
      have q : 0 < 1 - α * s := by nlinarith [mul_le_mul_of_nonneg_left hs.2 α0.le]
      have : P s ^ 2 ≤ P 0 ^ 2 * (1 - α * s) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ps.le tn 2
      calc up (up c) 0 * ((1 - α * s) ^ 2)⁻¹ = (P 0 ^ 2 * (1 - α * s) ^ 2)⁻¹ := by rw [mul_inv, ← eq_inv_of_mul_eq_one_left one]
        _ ≤ (P s ^ 2)⁻¹ := inv_anti₀ (by positivity) this
    rw [intervalIntegral.integral_const_mul, v] at m
    have := m.trans ((hP.square_part h ht.1.le ht.2.le).trans K)
    rw [mul_div_assoc', div_le_one (by linarith)] at this
    linarith
  have lim : Tendsto (fun t : ℝ => (up (up c) 0 + α) * t) (𝓝[<] 1) (𝓝 ((up (up c) 0 + α) * 1)) := (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto lim (b := 1) (by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using part t ht)
  linarith
end Optimal
end GaussianCenters
#print axioms GaussianCenters.Optimal.low_of_large
