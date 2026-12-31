import FiveStrict
/-! **The optimal profile** `P(χ)`: a minimizer of the value exists and is unique. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {c : ℕ → ℝ}

theorem inner_ae : ∀ᵐ t ∂(volume.restrict (Ι (0 : ℝ) 1)), t ∈ Ioo (0 : ℝ) 1 := by
  refine (ae_restrict_iff' measurableSet_uIoc).2 ?_
  filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s h1 h2
  rw [uIoc_of_le zero_le_one] at h2
  exact ⟨h2.1, h2.2.lt_of_ne h1⟩

/-- Fatou's lemma on the unit interval. -/
theorem unit_fatou {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} {C : ℝ} (hi : ∀ n, IntervalIntegrable (f n) volume 0 1)
    (h0 : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f n t) (hC : ∀ n, ∫ t in (0 : ℝ)..1, f n t ≤ C)
    (hl : ∀ t ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => f n t) atTop (𝓝 (F t))) :
    IntervalIntegrable F volume 0 1 ∧ ∫ t in (0 : ℝ)..1, F t ≤ C := by
  set ν := volume.restrict (Ι (0 : ℝ) 1) with hν
  have ae : ∀ᵐ t ∂ν, t ∈ Ioo (0 : ℝ) 1 := inner_ae
  have i1 : ∀ n, Integrable (f n) ν := fun n => intervalIntegrable_iff.1 (hi n)
  have m : AEStronglyMeasurable F ν := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (i1 n).aestronglyMeasurable) (ae.mono fun t ht => hl t ht)
  have F0 : ∀ᵐ t ∂ν, 0 ≤ F t := ae.mono fun t ht => ge_of_tendsto' (hl t ht) fun n => h0 n t ht
  have eq : ∀ G : ℝ → ℝ, ∫ t in (0 : ℝ)..1, G t = ∫ t, G t ∂ν := fun G => by rw [intervalIntegral.integral_of_le zero_le_one, hν, uIoc_of_le zero_le_one]
  have C0 : 0 ≤ C := le_trans (by rw [eq]; exact integral_nonneg_of_ae (ae.mono fun t ht => h0 0 t ht)) (hC 0)
  have key : ∫⁻ t, ENNReal.ofReal (F t) ∂ν ≤ ENNReal.ofReal C := by
    have e1 : ∫⁻ t, ENNReal.ofReal (F t) ∂ν = ∫⁻ t, liminf (fun n => ENNReal.ofReal (f n t)) atTop ∂ν := by
      refine lintegral_congr_ae (ae.mono fun t ht => ?_)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hl t ht)).liminf_eq.symm
    rw [e1]
    refine (lintegral_liminf_le' fun n => (i1 n).aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun x hx => ?_
    obtain ⟨n, hn⟩ := hx.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (i1 n) (ae.mono fun t ht => h0 n t ht), ← eq]
    exact ENNReal.ofReal_le_ofReal (hC n)
  have hi' : Integrable F ν := by
    refine ⟨m, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal F0]
    exact key.trans_lt ENNReal.ofReal_lt_top
  refine ⟨intervalIntegrable_iff.2 hi', ?_⟩
  rw [eq, integral_eq_lintegral_of_nonneg_ae F0 m]
  exact ENNReal.toReal_le_of_le_ofReal C0 key

theorem width_nonneg (h : Curve c) : 0 ≤ width c := le_csInf ⟨_, _, const_good, rfl⟩ (by rintro _ ⟨b, hb, rfl⟩; exact energy_nonneg h hb.toAdm)

/-- The start of a profile is bounded by its value. -/
theorem start_bound (h : Curve c) {b : ℝ → ℝ} (hb : Good b) : b 0 * ser c 1 ≤ 2 * energy c b := by
  have i := (hb.int h)
  have j : IntervalIntegrable (fun s => b 0 * (ser (up (up c)) s * (1 - max s 0))) volume 0 1 := (h.bend_int.mul_continuousOn (g := fun s => 1 - max s 0) (by fun_prop)).const_mul _
  have k := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one j i fun s hs => by
    have s0 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have a := mul_le_mul_of_nonneg_left (hb.toAdm.chord s0) (h.bend_nonneg s0.1)
    have := inv_nonneg.mpr (hb.nonneg s s0)
    rw [max_eq_left hs.1.le]
    linarith
  rw [intervalIntegral.integral_const_mul, h.above le_rfl zero_le_one, ser_zero, h.zero, sub_zero] at k
  unfold energy; linarith

/-- A profile is bounded below by its value. -/
theorem floor_bound (h : Curve c) {b : ℝ → ℝ} (hb : Good b) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : 1 - s ≤ 2 * energy c b * b s := by
  have p := hb.pos s hs
  have sub : uIcc s 1 ⊆ uIcc 0 1 := by rw [uIcc_of_le zero_le_one, uIcc_of_le hs.2.le]; exact Icc_subset_Icc_left hs.1
  have a := intervalIntegral.integral_mono_on_of_le_Ioo hs.2.le (intervalIntegrable_const (c := (b s)⁻¹)) (hb.recip.mono_set sub) fun u hu =>
    inv_anti₀ (hb.pos u ⟨hs.1.trans hu.1.le, hu.2⟩) (hb.anti ⟨hs.1, hs.2.le⟩ ⟨hs.1.trans hu.1.le, hu.2.le⟩ hu.1.le)
  have n : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ (b u)⁻¹ := fun u hu => inv_nonneg.mpr (hb.nonneg u hu)
  have b1 := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u => (b u)⁻¹) hs.1 hs.2.le le_rfl ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => n u ⟨hu.1.le, hu.2⟩)) hb.recip
  have b2 := intervalIntegral.integral_mono_on zero_le_one hb.recip (hb.int h) fun u hu => le_add_of_nonneg_left (mul_nonneg (h.bend_nonneg hu.1) (hb.nonneg u hu))
  rw [intervalIntegral.integral_const, smul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ p] at a
  have e : 2 * energy c b = ∫ s in (0:ℝ)..1, (ser (up (up c)) s * b s + (b s)⁻¹) := by unfold energy; ring
  rw [e]
  exact a.trans (mul_le_mul_of_nonneg_right (b1.trans b2) p.le)

/-- Two nearly optimal profiles are close at each point before one. -/
theorem optimal_close (h : Curve c) {M : ℝ} (M0 : 0 < M) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ a b, Good a → Good b → a 0 ≤ M → b 0 ≤ M → energy c a < width c + ε → energy c b < width c + ε → |a s - b s| < η := by
  have s1 : 0 < 1 - s := sub_pos.mpr hs.2
  refine ⟨(η / 2) ^ 2 * (η * (1 - s) / (2 * M)) / (8 * M ^ 3), by positivity, fun a b ha hb aM bM ea eb => ?_⟩
  have key : ∀ a b, Good a → Good b → a 0 ≤ M → b 0 ≤ M → energy c a < width c + (η / 2) ^ 2 * (η * (1 - s) / (2 * M)) / (8 * M ^ 3) → energy c b < width c + (η / 2) ^ 2 * (η * (1 - s) / (2 * M)) / (8 * M ^ 3) → a s < b s + η := by
    intro a b ha hb aM bM ea eb
    by_contra d
    have x := apart ha.toAdm hb.toAdm aM hs hη (not_lt.mp d)
    have y := energy_mid h ha hb aM bM
    have z := width_le h (ha.mid hb)
    have w := div_le_div_of_nonneg_right x (show 0 ≤ 8 * M ^ 3 by positivity)
    linarith
  rw [abs_lt]
  exact ⟨by linarith [key b a hb ha bM aM eb ea], by linarith [key a b ha hb aM bM ea eb]⟩

/-- **The minimizer exists.** -/
theorem exists_optimal (h : Curve c) (pos : 0 < ser c 1) : ∃ P, Good P ∧ energy c P = width c := by
  have W0 := width_nonneg h
  have ch (n : ℕ) : ∃ b, Good b ∧ energy c b < width c + 1 / ((n:ℝ) + 1) := by
    have n0 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨_, ⟨b, hb, rfl⟩, l⟩ := exists_lt_of_csInf_lt (⟨_, _, const_good, rfl⟩ : (energy c '' {b | Good b}).Nonempty) (lt_add_of_pos_right (width c) n0)
    exact ⟨b, hb, l⟩
  choose b hb eb using ch
  have t0 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have e1 (n : ℕ) : energy c (b n) ≤ width c + 1 := (eb n).le.trans (by
    have : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith)
  set M := 2 * (width c + 1) / ser c 1 with hM
  have M0 : 0 < M := by positivity
  have bM (n) : b n 0 ≤ M := by rw [hM, le_div_iff₀ pos]; linarith [start_bound h (hb n), e1 n]
  have cau (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : CauchySeq fun n => b n s := by
    refine Metric.cauchySeq_iff'.mpr fun η hη => ?_
    obtain ⟨ε, hε, k⟩ := optimal_close h M0 hs hη
    obtain ⟨N, hN⟩ := (t0.eventually_lt_const hε).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact k _ _ (hb n) (hb N) (bM n) (bM N) ((eb n).trans (by linarith [hN n hn])) ((eb N).trans (by linarith [hN N le_rfl]))
  have lims (s : ℝ) : ∃ l, s ∈ Ico (0:ℝ) 1 → Tendsto (fun n => b n s) atTop (𝓝 l) := by
    by_cases hs : s ∈ Ico (0:ℝ) 1
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cau s hs); exact ⟨l, fun _ => hl⟩
    · exact ⟨0, fun c => absurd c hs⟩
  choose f hf using lims
  have cl {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have half : Half f := by
    refine ⟨fun x hx y hy hxy => le_of_tendsto_of_tendsto' (hf y hy) (hf x hx) fun n => (hb n).anti (cl hx) (cl hy) hxy, ?_, fun s hs => ?_⟩
    · refine conc_of_tri (convex_Ico 0 1) fun x hx z hz y xy yz => ?_
      have hy : y ∈ Ico (0:ℝ) 1 := ⟨hx.1.trans xy.le, yz.trans hz.2⟩
      exact le_of_tendsto_of_tendsto' (((hf x hx).mul_const _).add ((hf z hz).mul_const _)) ((hf y hy).mul_const _) fun n => tri (hb n).conc (cl hx) (cl hz) xy.le yz.le
    · have lo (n) : (1 - s) / (2 * (width c + 1)) ≤ b n s := by
        rw [div_le_iff₀ (by positivity)]
        have := floor_bound h (hb n) hs
        have p := (hb n).pos s hs
        nlinarith [e1 n]
      have : 0 < 1 - s := sub_pos.mpr hs.2
      exact lt_of_lt_of_le (by positivity) (ge_of_tendsto' (hf s hs) lo)
  have adm := half.adm
  have ptw (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Tendsto (fun n => b n t) atTop (𝓝 (close f t)) := by rw [close_eq ht.2]; exact hf t ⟨ht.1.le, ht.2⟩
  have ptw' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : Tendsto (fun n => (b n t)⁻¹) atTop (𝓝 (close f t)⁻¹) := (ptw t ht).inv₀ (adm.pos t ⟨ht.1.le, ht.2⟩).ne'
  have E (n) : ∫ s in (0:ℝ)..1, (ser (up (up c)) s * b n s + (b n s)⁻¹) = 2 * energy c (b n) := by unfold energy; ring
  have io {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have rcp := (unit_fatou (C := 2 * (width c + 1)) (fun n => (hb n).recip) (fun n t ht => inv_nonneg.mpr ((hb n).nonneg t (io ht))) (fun n => by
    have := intervalIntegral.integral_mono_on zero_le_one (hb n).recip ((hb n).int h) fun u hu => le_add_of_nonneg_left (mul_nonneg (h.bend_nonneg hu.1) ((hb n).nonneg u hu))
    rw [E] at this; linarith [e1 n]) ptw').1
  have good : Good (close f) := ⟨adm, rcp⟩
  refine ⟨close f, good, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (width_le h good)⟩
  obtain ⟨N, hN⟩ := (t0.eventually_lt_const hε).exists_forall_of_atTop
  have := (unit_fatou (f := fun n s => ser (up (up c)) s * b (n + N) s + (b (n + N) s)⁻¹) (F := fun s => ser (up (up c)) s * close f s + (close f s)⁻¹) (C := 2 * (width c + ε)) (fun n => (hb _).int h)
    (fun n t ht => add_nonneg (mul_nonneg (h.bend_nonneg ht.1.le) ((hb _).nonneg t (io ht))) (inv_nonneg.mpr ((hb _).nonneg t (io ht)))) (fun n => by
      rw [E]; linarith [eb (n + N), hN (n + N) (Nat.le_add_left _ _)]) (fun t ht => by
      have a := ((tendsto_add_atTop_iff_nat N).mpr (ptw t ht))
      have b' := ((tendsto_add_atTop_iff_nat N).mpr (ptw' t ht))
      exact (a.const_mul _).add b')).2
  unfold energy; linarith

/-- **The minimizer is unique.** -/
theorem optimal_unique (h : Curve c) {P Q : ℝ → ℝ} (hP : Good P) (hQ : Good Q) (eP : energy c P = width c) (eQ : energy c Q = width c) : EqOn P Q (Icc 0 1) := by
  have a : EqOn P Q (Ico 0 1) := fun s hs => by
    have P0 := hP.pos 0 ⟨le_rfl, one_pos⟩
    refine eq_of_abs_sub_le_all fun η hη => ?_
    obtain ⟨ε, hε, k⟩ := optimal_close h (M := max (P 0) (Q 0)) (P0.trans_le (le_max_left _ _)) hs hη
    exact (k P Q hP hQ (le_max_left _ _) (le_max_right _ _) (by linarith) (by linarith)).le
  have d : closure (Ico (0:ℝ) 1) = Icc 0 1 := closure_Ico zero_ne_one
  exact a.of_subset_closure hP.cont hQ.cont Ico_subset_Icc_self d.ge
end GaussianCenters
#print axioms GaussianCenters.exists_optimal
#print axioms GaussianCenters.optimal_unique
