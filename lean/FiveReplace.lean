import FiveFixed
/-! **Replacement by the Gaussian field** (Lemma 3), for general row functions with marks: the mean of the largest score
and the mean of the supremum of the Gaussian field with the same covariance, divided by `√d`, differ by a null sequence. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C L : ℝ} {n n' d : ℕ → ℕ}

/-- The limit points of the mean of the largest score do not depend on the number of rows. -/
theorem peak_same [Nonempty (Fin r)] (hr : 0 < r) (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hn' : Tendsto (fun k => (n' k : ℝ) / d k) atTop atTop) :
    Tendsto (fun k => ∫ z, peak F z ∂rowlaw ν (n k) (d k) - ∫ z, peak F z ∂rowlaw ν (n' k) (d k)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA⟩ := peak_two (ν := ν) hr h hL L0 cen hd hn (show 0 < ε / 8 by positivity)
  obtain ⟨A', hA'⟩ := peak_two (ν := ν) hr h hL L0 cen hd hn' (show 0 < ε / 8 by positivity)
  set β := 8 * (|A| + |A'| + 1) / ε with hβ
  have β0 : 0 < β := by positivity
  have a1 : A / β ≤ ε / 8 := by
    rw [div_le_iff₀ β0, hβ]; field_simp; linarith [le_abs_self A, abs_nonneg A']
  have a2 : A' / β ≤ ε / 8 := by
    rw [div_le_iff₀ β0, hβ]; field_simp; linarith [le_abs_self A', abs_nonneg A]
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hA β β0).and (hA' β β0))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hK k hk
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

/-- **Lemma 3 (Replacement)**, for a general row function with marks. -/
theorem replace_limit (hr : 0 < r) (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop)
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {Z : ∀ k, St (d k) (Fin r) → Ω k → ℝ} (g : ∀ k, GaussField (Z k) (P k) (rowcov F ν)) :
    Tendsto (fun k => ∫ z, peak F z ∂rowlaw ν (n k) (d k) - (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, Z k u ω ∂P k) atTop (𝓝 0) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have : Nonempty Y := ν.nonempty_of_neZero
  have ex (k : ℕ) : ∃ N : ℕ, r ≤ d k → ((k : ℝ) * d k ≤ N ∧ |∫ z, peak F z ∂rowlaw ν N (d k) - (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, Z k u ω ∂P k| ≤ 1 / (k + 1)) := by
    by_cases hk : r ≤ d k
    · have q : 0 < √(d k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hr.trans_le hk))
      have t := ((fixed_limit h hL L0 cen hr hk (g k)).2.const_mul (√(d k : ℝ))⁻¹)
      simp only [inv_mul_cancel_left₀ q.ne'] at t
      have e1 := (Metric.tendsto_nhds.mp t) (1 / (k + 1)) (by positivity)
      obtain ⟨N, h1, h2⟩ := (e1.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((k : ℝ) * d k))).exists
      exact ⟨N, fun _ => ⟨h2, by rw [Real.dist_eq] at h1; exact h1.le⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose n' hn' using ex
  have big := hd.eventually_ge_atTop r
  have t' : Tendsto (fun k => (n' k : ℝ) / d k) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
    filter_upwards [big] with k hk
    have : (0:ℝ) < d k := Nat.cast_pos.mpr (hr.trans_le hk)
    exact (le_div_iff₀ this).mpr (hn' k hk).1
  have a := peak_same (ν := ν) hr h hL L0 cen hd hn t'
  have b : Tendsto (fun k => ∫ z, peak F z ∂rowlaw ν (n' k) (d k) - (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, Z k u ω ∂P k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [big] with k hk
    exact (hn' k hk).2
  have := a.add b
  rw [add_zero] at this
  refine this.congr fun k => ?_
  ring
end GaussianCenters
#print axioms GaussianCenters.replace_limit
