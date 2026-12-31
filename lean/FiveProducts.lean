import FivePair
/-! **Proposition 5, parts (1) and (2), as stated in the paper.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

theorem slope_pos (h : Simplex r e) : 0 < slope e := by
  unfold slope
  have := crown_nonneg h
  positivity

namespace Procedure
variable {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Procedure Ω n d (Matrix (Fin d) (Fin r) ℝ)) (T : ℕ)

theorem Sound.mono {s s' ε ε' : ℝ} (hs : s ≤ s') (hε : ε ≤ ε') {p : Ω × Matrix (Fin n) (Fin d) ℝ} (h : P.Sound T e s ε p) : P.Sound T e s' ε' p := by
  refine ⟨h.1.trans hs, h.2.frame, fun j hj => (h.2.predict j hj).trans (add_le_add_right ?_ _)⟩
  rw [le_iff, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr hε)
end Procedure

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ}
  (P : ∀ k, Procedure (Ω k) (n k) (d k) (Matrix (Fin (d k)) (Fin r) ℝ))

/-- **Proposition 5 (1).** A procedure returns a frame after `T` products and `p = T + r = o(d)`. Then its score is, up to `ε` and with
probability tending to one, the value of a random list of length `p`, which is feasible at slack `ε I`, for each fixed `ε > 0`. -/
theorem products_few (h : Simplex r e) (hQ : ∀ k ω X, ((P k).result (T k) ω X)ᵀ * (P k).result (T k) ω X = 1)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hT : Tendsto (fun k => ((T k + r : ℕ) : ℝ) / d k) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | ¬(|(P k).frameval (T k) e p - tale (T k + r) ((P k).vees (T k) p) ((P k).zees (T k) e p)| ≤ ε ∧
      Feasible e (T k + r) (ε • 1) ((P k).vees (T k) p) ((P k).zees (T k) e p))}) atTop (𝓝 0) := by
  have s0 := slope_pos h
  set δ := min 1 ((ε / slope e) ^ 2) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have δ1 : slope e * √δ ≤ ε := by
    have : √δ ≤ ε / slope e := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ slope e * (ε / slope e) := mul_le_mul_of_nonneg_left this s0.le
      _ = ε := by field_simp
  have lim := sound_limit h ρ P hQ hd hn δ0 ((min_le_left _ _).trans (by norm_num)) (lt_min hε one_pos) (min_le_right ε 1) (by
    filter_upwards [hT.eventually (gt_mem_nhds (half_pos δ0)), hd.eventually_gt_atTop 0] with k hk dk
    rw [div_lt_iff₀ (Nat.cast_pos.mpr dk)] at hk
    push_cast at hk; exact hk.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun k => measure_mono fun p hp f => hp ?_
  exact Procedure.Sound.mono (P k) (T k) δ1 (min_le_left _ _) f

/-- **Proposition 5 (2).** For `T = ⌊δ d⌋` with `0 < δ < 1/2` fixed the same holds with score error `C √δ`, where `C` depends on the number of centers only. -/
theorem products_many (h : Simplex r e) : ∃ C > 0, ∀ {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d : ℕ → ℕ}
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (Matrix (Fin (d k)) (Fin r) ℝ)) {δ : ℝ} (_ : 0 < δ) (_ : δ < 1 / 2)
    (_ : ∀ k ω X, ((P k).result ⌊δ * d k⌋₊ ω X)ᵀ * (P k).result ⌊δ * d k⌋₊ ω X = 1) (_ : Tendsto d atTop atTop) (_ : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {ε : ℝ} (_ : 0 < ε),
    Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | ¬(|(P k).frameval ⌊δ * d k⌋₊ e p - tale (⌊δ * d k⌋₊ + r) ((P k).vees ⌊δ * d k⌋₊ p) ((P k).zees ⌊δ * d k⌋₊ e p)| ≤ C * √δ ∧
      Feasible e (⌊δ * d k⌋₊ + r) (ε • 1) ((P k).vees ⌊δ * d k⌋₊ p) ((P k).zees ⌊δ * d k⌋₊ e p))}) atTop (𝓝 0) := by
  refine ⟨slope e * 2, mul_pos (slope_pos h) two_pos, fun {Ω} _ ρ _ {n d} P δ δ0 δ1 hQ hd hn ε hε => ?_⟩
  have lim := sound_limit h ρ P (T := fun k => ⌊δ * d k⌋₊) hQ hd hn (δ := 4 * δ) (by positivity) (by linarith) (lt_min hε one_pos) (min_le_right ε 1) (by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hd
    filter_upwards [this.eventually_ge_atTop (r / δ)] with k hk
    have a := Nat.floor_le (show 0 ≤ δ * (d k : ℝ) by positivity)
    simp only [Function.comp] at hk
    rw [div_le_iff₀ δ0] at hk
    linarith)
  have e4 : √(4 * δ) = 2 * √δ := by rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun k => measure_mono fun p hp f => hp ?_
  exact Procedure.Sound.mono (P k) _ (by rw [e4]; exact le_of_eq (by ring)) (min_le_left _ _) f
end GaussianCenters
#print axioms GaussianCenters.products_many
#print axioms GaussianCenters.products_few
