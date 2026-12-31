import FiveClose
/-! **Strict convexity of the value** and separation of concave profiles in mean square. -/
open MeasureTheory Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {c : ℕ → ℝ} {a b : ℝ → ℝ} {M : ℝ}

theorem recip_mid {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (xM : x ≤ M) (yM : y ≤ M) : ((x + y) / 2)⁻¹ + (x - y) ^ 2 / (4 * M ^ 3) ≤ (x⁻¹ + y⁻¹) / 2 := by
  have M0 : 0 < M := hx.trans_le xM
  have e : (x⁻¹ + y⁻¹) / 2 - ((x + y) / 2)⁻¹ = (x - y) ^ 2 / (2 * x * y * (x + y)) := by field_simp; ring
  have l : 2 * x * y * (x + y) ≤ 4 * M ^ 3 := by
    have h1 : x * y ≤ M * M := mul_le_mul xM yM hy.le M0.le
    have h2 : x * y * (x + y) ≤ M * M * (2 * M) := mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    nlinarith
  have := div_le_div_of_nonneg_left (sq_nonneg (x - y)) (show 0 < 2 * x * y * (x + y) by positivity) l
  linarith

theorem Good.mid (ha : Good a) (hb : Good b) : Good fun s => (a s + b s) / 2 where
  cont := (ha.cont.add hb.cont).div_const 2
  anti := fun x hx y hy hxy => by have := ha.anti hx hy hxy; have := hb.anti hx hy hxy; linarith
  conc := conc_of_tri (convex_Icc 0 1) fun x hx z hz y xy yz => by
    have := tri ha.conc hx hz xy.le yz.le
    have := tri hb.conc hx hz xy.le yz.le
    linarith
  nonneg s hs := by have := ha.nonneg s hs; have := hb.nonneg s hs; linarith
  pos s hs := by have := ha.pos s hs; have := hb.pos s hs; linarith
  recip := by
    have bd := (ha.recip.add hb.recip).norm
    have m : ContinuousOn (fun s => ((a s + b s) / 2)⁻¹) (Ioo 0 1) := ((ha.cont.add hb.cont).div_const 2).mono Ioo_subset_Icc_self |>.inv₀ fun s hs => by
      have := ha.pos s ⟨hs.1.le, hs.2⟩; have := hb.pos s ⟨hs.1.le, hs.2⟩; simp only [Pi.add_apply]; positivity
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at bd ⊢
    refine Integrable.mono' bd (m.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have x := ha.pos s ⟨hs.1.le, hs.2⟩
    have y := hb.pos s ⟨hs.1.le, hs.2⟩
    have := recip_mid x y (le_max_left _ _) (le_max_right _ _)
    have q : 0 ≤ (a s - b s) ^ 2 / (4 * max (a s) (b s) ^ 3) := by have := x.trans_le (le_max_left (a s) (b s)); positivity
    have i1 := inv_pos.mpr x
    have i2 := inv_pos.mpr y
    rw [Real.norm_of_nonneg (by positivity)]
    rw [Real.norm_of_nonneg (by positivity)]
    linarith

theorem Good.int (h : Curve c) (hb : Good b) : IntervalIntegrable (fun s => ser (up (up c)) s * b s + (b s)⁻¹) volume 0 1 := (Good.bend h hb.toAdm).add hb.recip

/-- **Strict convexity.** -/
theorem energy_mid (h : Curve c) (ha : Good a) (hb : Good b) (aM : a 0 ≤ M) (bM : b 0 ≤ M) :
    energy c (fun s => (a s + b s) / 2) + (∫ s in (0:ℝ)..1, (a s - b s) ^ 2) / (8 * M ^ 3) ≤ (energy c a + energy c b) / 2 := by
  have sq : IntervalIntegrable (fun s => (a s - b s) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]; exact (ha.cont.sub hb.cont).pow 2
  have i1 := (ha.mid hb).int h
  have i2 := sq.div_const (4 * M ^ 3)
  have k := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (i1.add i2) (((ha.int h).add (hb.int h)).div_const 2) fun s hs => by
    have s' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have s0 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have := recip_mid (ha.pos s s') (hb.pos s s') ((ha.anti ⟨le_rfl, zero_le_one⟩ s0 hs.1.le).trans aM) ((hb.anti ⟨le_rfl, zero_le_one⟩ s0 hs.1.le).trans bM)
    linarith
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_add (ha.int h) (hb.int h)] at k
  have e : (∫ s in (0:ℝ)..1, (a s - b s) ^ 2) / (8 * M ^ 3) = 1 / 2 * ((∫ s in (0:ℝ)..1, (a s - b s) ^ 2) / (4 * M ^ 3)) := by ring
  unfold energy
  rw [e]; linarith

/-- **Separation at a point gives separation in mean square.** -/
theorem apart (ha : Adm a) (hb : Adm b) (aM : a 0 ≤ M) {s η : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hη : 0 < η) (d : b s + η ≤ a s) :
    (η / 2) ^ 2 * (η * (1 - s) / (2 * M)) ≤ ∫ u in (0:ℝ)..1, (a u - b u) ^ 2 := by
  have s0 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have aM' : a s ≤ M := (ha.anti ⟨le_rfl, zero_le_one⟩ s0 hs.1).trans aM
  have ηM : η ≤ M := by have := hb.nonneg s s0; linarith
  have M0 : 0 < M := hη.trans_le ηM
  have s1 : 0 < 1 - s := sub_pos.mpr hs.2
  set ρ := η * (1 - s) / (2 * M) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 1 - s := by rw [hρ, div_le_iff₀ (by positivity)]; nlinarith
  have ρM : ρ * M = η * (1 - s) / 2 := by rw [hρ]; field_simp
  have sq : IntervalIntegrable (fun s => (a s - b s) ^ 2) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]; exact (ha.cont.sub hb.cont).pow 2
  have sub : uIcc s (s + ρ) ⊆ uIcc 0 1 := by rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hs.1 (by linarith)
  have low : (η / 2) ^ 2 * ρ ≤ ∫ u in s..(s + ρ), (a u - b u) ^ 2 := by
    have := intervalIntegral.integral_mono_on (show s ≤ s + ρ by linarith) (intervalIntegrable_const (c := (η / 2) ^ 2)) (sq.mono_set sub) fun u hu => by
      have u0 : u ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hu.1, by linarith [hu.2]⟩
      have t := tri ha.conc s0 ⟨zero_le_one, le_rfl⟩ hu.1 u0.2
      have n1 := ha.nonneg 1 ⟨zero_le_one, le_rfl⟩
      have bu := hb.anti s0 u0 hu.1
      have w : a s * (u - s) ≤ M * ρ := mul_le_mul aM' (by linarith [hu.2]) (by linarith [hu.1]) M0.le
      have k : (a s - η / 2) * (1 - s) ≤ a u * (1 - s) := by nlinarith [mul_nonneg n1 (sub_nonneg.mpr hu.1)]
      have k' := le_of_mul_le_mul_right k s1
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at this
    linarith
  refine low.trans ?_
  have := intervalIntegral.integral_mono_interval (μ := volume) (f := fun u => (a u - b u) ^ 2) hs.1 (show s ≤ s + ρ by linarith) (show s + ρ ≤ 1 by linarith) (ae_of_all _ fun u => sq_nonneg _) sq
  exact this
end GaussianCenters
#print axioms GaussianCenters.energy_mid
#print axioms GaussianCenters.apart
