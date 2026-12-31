import FivePeak
import PursuitFrameExist
/-! **The limit of the largest score.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C L : ℝ} {n d : ℕ}

theorem exists_law (h : r ≤ d) : ∃ ρ : Measure (St d (Fin r)), IsProbabilityMeasure ρ ∧ ∀ [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)], Rotation.Invariant (ρ.map fr) := by
  let i1 : MeasurableSpace (Matrix (Fin d) (Fin r) ℝ) := borel _
  have i2 : BorelSpace (Matrix (Fin d) (Fin r) ℝ) := ⟨rfl⟩
  obtain ⟨σ, pσ, inv⟩ := Rotation.exists_invariant h
  obtain ⟨ρ, pρ, e⟩ := Projection.Gibbs.exists_state inv
  refine ⟨ρ, pρ, @fun j1 j2 => ?_⟩
  have : j1 = i1 := j2.measurable_eq
  subst this
  rw [e]; exact inv

theorem state_nonempty (h : r ≤ d) : Nonempty (St d (Fin r)) := by
  obtain ⟨ρ, _, -⟩ := exists_law h
  exact ρ.nonempty_of_neZero

variable {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ]

/-- The mass of a ball of frames. -/
theorem ball_state (inv : ∀ [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)], Rotation.Invariant (ρ.map fr)) (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) (u : St d (Fin r)) :
    MeasurableSet {v | dist (point v) (point u) ≤ ε} ∧ 1 ≤ (1 + 2 / ε) ^ (d * r) * ρ.real {v | dist (point v) (point u) ≤ ε} := by
  let i1 : MeasurableSpace (Matrix (Fin d) (Fin r) ℝ) := borel _
  have i2 : BorelSpace (Matrix (Fin d) (Fin r) ℝ) := ⟨rfl⟩
  have m := (fr_embed (N := d) (r := Fin r)).measurable
  have pm : IsProbabilityMeasure (ρ.map fr) := Measure.isProbabilityMeasure_map m.aemeasurable
  have s : 0 < √(r:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have e : {v : St d (Fin r) | dist (point v) (point u) ≤ ε} = fr ⁻¹' {U | dist (Projection.Law.vec U) (Projection.Law.vec (fr u)) ≤ ε * √r} := by
    ext v
    simp only [mem_ofPred_eq, mem_preimage, point, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr s)]
    rw [inv_mul_le_iff₀ s, mul_comm]
  have c : MeasurableSet {U : Matrix (Fin d) (Fin r) ℝ | dist (Projection.Law.vec U) (Projection.Law.vec (fr u)) ≤ ε * √r} :=
    (isClosed_le (Projection.Law.vec_continuous.dist continuous_const) continuous_const).measurableSet
  rw [e]
  refine ⟨m c, ?_⟩
  have b := ball_mass (σ := ρ.map fr) inv (Projection.Gibbs.fr_unit u) (show 0 < ε * √r by positivity)
  have q : 2 * √(r:ℝ) / (ε * √r) = 2 / ε := by field_simp
  rw [q, Measure.map_apply m c, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal] at b
  exact b

/-- **The largest score is at most the log normalizer** up to a modulus. -/
theorem peak_le_lz [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 ≤ L) (cen : ∀ y, mean (onScores F y) = 0) (hr : 0 < r) (hd : r ≤ d) (n0 : 0 < n)
    (inv : ∀ [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)], Rotation.Invariant (ρ.map fr))
    {ε β g : ℝ} (hε : 0 < ε) (hβ : 0 < β) (z : Fin n → Y × (Fin d → ℝ)) (hg : ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → dist a b ≤ ε → |fld ν (turnval F) z a - fld ν (turnval F) z b| ≤ g) :
    peak F z ≤ g + (lz ρ (heat F (β * √((d:ℝ) / n)) z) / (β * d) + r * Real.log (1 + 2 / ε) / β) := by
  have d0 : 0 < d := hr.trans_le hd
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have ne := state_nonempty hd
  refine ciSup_le fun u => ?_
  obtain ⟨mA, hA⟩ := ball_state inv hr hε u
  set A := {v : St d (Fin r) | dist (point v) (point u) ≤ ε} with hAd
  have b := exp_int (heat_left h.meas (β * √((d:ℝ) / n)) z) (heat_le h _ z) ρ
  have low : ρ.real A * Real.exp (β * d * (score F z u - g)) ≤ ∫ v, Real.exp (heat F (β * √((d:ℝ) / n)) z v) ∂ρ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) b.integrableOn mA fun v hv => ?_).trans (setIntegral_le_integral b (Eventually.of_forall fun v => (Real.exp_pos _).le))
    refine Real.exp_le_exp.mpr ?_
    rw [heat_score F n0 d0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hg (point v) (point u) (point_norm hr v).le (point_norm hr u).le hv
    rw [fld_score h hL L0 cen hr hd, fld_score h hL L0 cen hr hd] at this
    linarith [(abs_le.mp this).1]
  have c1 : 1 ≤ 1 + 2 / ε := by have : 0 ≤ 2 / ε := by positivity
                                linarith
  have pA : 0 < ρ.real A := by
    by_contra no
    have : ρ.real A = 0 := le_antisymm (not_lt.mp no) measureReal_nonneg
    rw [this, mul_zero] at hA; linarith
  have l1 := Real.log_le_log (by positivity) low
  rw [Real.log_mul pA.ne' (Real.exp_pos _).ne', Real.log_exp] at l1
  have l2 := Real.log_nonneg hA
  rw [Real.log_mul (by positivity) pA.ne', Real.log_pow] at l2
  push_cast at l2
  change _ ≤ lz ρ (heat F (β * √((d:ℝ) / n)) z) at l1
  have l3 : β * d * (score F z u - g) ≤ lz ρ (heat F (β * √((d:ℝ) / n)) z) + d * r * Real.log (1 + 2 / ε) := by linarith
  have l4 : score F z u - g ≤ (lz ρ (heat F (β * √((d:ℝ) / n)) z) + d * r * Real.log (1 + 2 / ε)) / (β * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have e : (lz ρ (heat F (β * √((d:ℝ) / n)) z) + d * r * Real.log (1 + 2 / ε)) / (β * d) = lz ρ (heat F (β * √((d:ℝ) / n)) z) / (β * d) + r * Real.log (1 + 2 / ε) / β := by
    field_simp
  linarith

/-- **The mean of the largest score**, compared with the mean log normalizer uniformly in the size. -/
theorem mean_peak [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0) (hr : 0 < r) {τ : ℝ} (hτ : 0 < τ) :
    ∃ A : ℝ, ∀ (d n : ℕ), r ≤ d → 0 < n → ∀ (ρ : Measure (St d (Fin r))) [IsProbabilityMeasure ρ], (∀ [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)], Rotation.Invariant (ρ.map fr)) → ∀ β : ℝ, 0 < β →
      free F ν ρ n (β * √((d:ℝ) / n)) / d / β ≤ ∫ z, peak F z ∂rowlaw ν n d ∧
      ∫ z, peak F z ∂rowlaw ν n d ≤ free F ν ρ n (β * √((d:ℝ) / n)) / d / β + τ + A / β := by
  have K0 : 0 < L * √r := mul_pos L0 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
  obtain ⟨ε, ε0, H⟩ := Slide.modulus (ν := ν) (m := r) K0 hr hτ
  refine ⟨r * Real.log (1 + 2 / ε), fun d n hd n0 ρ pρ inv β hβ => ?_⟩
  have d0 : 0 < d := hr.trans_le hd
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have ne := state_nonempty hd
  have ip := peak_int (ν := ν) (n := n) (d := d) h hL
  have il := free_int (ν := ν) (ρ := ρ) (n := n) h (β * √((d:ℝ) / n))
  constructor
  · have m := integral_mono il (ip.const_mul (β * d)) fun z => lz_le_peak h n0 d0 hβ.le z
    rw [integral_const_mul] at m
    rw [div_div, div_le_iff₀ (by positivity)]
    change ∫ z, lz ρ (heat F (β * √((d:ℝ) / n)) z) ∂rowlaw ν n d ≤ _
    linarith
  · obtain ⟨g, g1, -, g3, g4⟩ := H d n d0 n0 (turnval F) (turn_slide h hL L0.le)
    have j : Integrable (fun z => g z + (lz ρ (heat F (β * √((d:ℝ) / n)) z) / (β * d) + r * Real.log (1 + 2 / ε) / β)) (rowlaw ν n d) := g1.add ((il.div_const _).add (integrable_const _))
    have m := integral_mono_ae ip j (by
      filter_upwards [g4] with z hz
      exact peak_le_lz h hL L0.le cen hr hd n0 inv ε0 hβ z hz)
    have jj : Integrable (fun z => lz ρ (heat F (β * √((d:ℝ) / n)) z) / (β * d) + r * Real.log (1 + 2 / ε) / β) (rowlaw ν n d) := (il.div_const _).add (integrable_const _)
    rw [integral_add g1 jj, integral_add (il.div_const _) (integrable_const _), integral_div] at m
    simp only [integral_const, probReal_univ, one_smul] at m
    have e : free F ν ρ n (β * √((d:ℝ) / n)) / d / β = (∫ z, lz ρ (heat F (β * √((d:ℝ) / n)) z) ∂rowlaw ν n d) / (β * d) := by rw [div_div, mul_comm (d:ℝ) β]; rfl
    rw [e]
    linarith

section limit
variable {n d : ℕ → ℕ}

/-- The limit at one temperature. -/
theorem beta_limit [Nonempty (Fin r)] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {β : ℝ} (hβ : 0 ≤ β)
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, ∀ [MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)], Rotation.Invariant ((ρ k).map fr)) :
    Tendsto (fun k => free F ν (ρ k) (n k) (β * √((d k : ℝ) / n k)) / d k / β) atTop (𝓝 (cold (fun R => β ^ 2 * total F ν R) / β)) := by
  have hb : Loose (|β| * C) fun y x => β * F y x := h.mul β
  have hb2 (y : Y) : Lip (β * L) (onScores (fun y x => β * F y x) y) := fun u v => by
    have := mul_le_mul_of_nonneg_left (hL y u v) hβ
    change β * onScores F y u ≤ β * onScores F y v + β * L * ‖u - v‖
    linarith
  have hb3 (y : Y) : mean (onScores (fun y x => β * F y x) y) = 0 := by
    change ∫ x, β * onScores F y x ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0
    rw [integral_const_mul]
    have := cen y
    rw [mean] at this
    rw [this, mul_zero]
  have w := (whole_limit (ν := ν) hb hb2 hb3 hd hn ρ inv).div_const β
  rw [total_smul] at w
  exact w.congr fun k => by rw [free_scale]

/-- Bounds for the largest score at one temperature. -/
theorem peak_pre [Nonempty (Fin r)] (hr : 0 < r) (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (rd : ∀ k, r ≤ d k) {τ : ℝ} (hτ : 0 < τ) :
    ∃ A : ℝ, ∀ β : ℝ, 0 < β → ∀ᶠ k in atTop, cold (fun R => β ^ 2 * total F ν R) / β - τ ≤ ∫ z, peak F z ∂rowlaw ν (n k) (d k) ∧ ∫ z, peak F z ∂rowlaw ν (n k) (d k) ≤ cold (fun R => β ^ 2 * total F ν R) / β + τ + A / β := by
  have : Nonempty Y := ν.nonempty_of_neZero
  obtain ⟨A, hA⟩ := mean_peak (ν := ν) h hL L0 cen hr (show 0 < τ / 2 by positivity)
  choose ρ pρ inv using fun k => exists_law (rd k)
  refine ⟨A, fun β hβ => ?_⟩
  have lim := beta_limit (ν := ν) h hL cen hd hn hβ.le ρ fun k => inv k
  filter_upwards [(Metric.tendsto_nhds.mp lim) (τ / 2) (by positivity), hn.eventually_gt_atTop 0] with k h1 h2
  have n0 : 0 < n k := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z] at h2; simp at h2
  obtain ⟨a1, a2⟩ := hA (d k) (n k) (rd k) n0 (ρ k) (inv k) β hβ
  rw [Real.dist_eq, abs_lt] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- Bounds for the largest score at one temperature, when the dimension may start small. -/
theorem peak_two [Nonempty (Fin r)] (hr : 0 < r) (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {τ : ℝ} (hτ : 0 < τ) :
    ∃ A : ℝ, ∀ β : ℝ, 0 < β → ∀ᶠ k in atTop, cold (fun R => β ^ 2 * total F ν R) / β - τ ≤ ∫ z, peak F z ∂rowlaw ν (n k) (d k) ∧ ∫ z, peak F z ∂rowlaw ν (n k) (d k) ≤ cold (fun R => β ^ 2 * total F ν R) / β + τ + A / β := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hd.eventually_ge_atTop r)
  obtain ⟨A, hA⟩ := peak_pre (ν := ν) (n := fun k => n (k + K)) (d := fun k => d (k + K)) hr h hL L0 cen ((tendsto_add_atTop_iff_nat K).mpr hd) ((tendsto_add_atTop_iff_nat K).mpr hn) (fun k => hK _ (Nat.le_add_left _ _)) hτ
  refine ⟨A, fun β hβ => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA β hβ)
  refine eventually_atTop.mpr ⟨N + K, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show K ≤ k by omega)
  exact hN j (by omega)

/-- **An upper bound for the largest score.** -/
theorem peak_up [Nonempty (Fin r)] (hr : 0 < r) (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {W : ℝ} (hW : ∀ δ : ℝ, 0 < δ → ∀ᶠ β : ℝ in atTop, cold (fun R => β ^ 2 * total F ν R) / β ≤ W + δ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∫ z, peak F z ∂rowlaw ν (n k) (d k) ≤ W + δ := by
  obtain ⟨A, hA⟩ := peak_two (ν := ν) hr h hL L0 cen hd hn (show 0 < δ / 4 by positivity)
  have q : Tendsto (fun β : ℝ => A / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨β, ⟨h1, h2⟩, h3⟩ := (((hW (δ / 4) (by positivity)).and (q.eventually (ge_mem_nhds (show 0 < δ / 4 by positivity)))).and (eventually_gt_atTop 0)).exists
  filter_upwards [hA β h3] with k hk
  linarith [hk.2]

/-- **The limit of the mean of the largest score.** -/
theorem peak_limit [Nonempty (Fin r)] (hr : 0 < r) (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {W : ℝ} (hW : Tendsto (fun β : ℝ => cold (fun R => β ^ 2 * total F ν R) / β) atTop (𝓝 W)) :
    Tendsto (fun k => ∫ z, peak F z ∂rowlaw ν (n k) (d k)) atTop (𝓝 W) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨A, hA⟩ := peak_two (ν := ν) hr h hL L0 cen hd hn (show 0 < (W - a) / 2 by linarith)
    obtain ⟨β, h1, h3⟩ := ((hW.eventually (lt_mem_nhds (show a + (W - a) / 2 < W by linarith))).and (eventually_gt_atTop 0)).exists
    filter_upwards [hA β h3] with k hk
    linarith [hk.1]
  · filter_upwards [peak_up (ν := ν) (W := W) hr h hL L0 cen hd hn (fun δ hδ => hW.eventually (ge_mem_nhds (by linarith))) (show 0 < (a - W) / 2 by linarith)] with k hk
    linarith
end limit
end GaussianCenters
#print axioms GaussianCenters.peak_limit
