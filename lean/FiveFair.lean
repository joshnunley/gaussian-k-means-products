import FiveStage
/-! **Means over many rows.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {Y : Type} [MeasurableSpace Y]

/-- Chebyshev for independent rows. -/
theorem cheb {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {F : E → ℝ} (mF : Measurable F) (hF : MemLp F 2 μ) (n : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi fun _ : Fin n => μ) {x | c ≤ |∑ l, F (x l) - n * ∫ y, F y ∂μ|} ≤ ENNReal.ofReal (n * Var[F; μ] / c ^ 2) := by
  have m (l : Fin n) : MemLp (fun x : Fin n → E => F (x l)) 2 (Measure.pi fun _ : Fin n => μ) := hF.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) l)
  have M : MemLp (∑ l : Fin n, fun x : Fin n → E => F (x l)) 2 (Measure.pi fun _ : Fin n => μ) := memLp_finsetSum' _ fun l _ => m l
  have v : Var[∑ l : Fin n, fun x : Fin n → E => F (x l); Measure.pi fun _ : Fin n => μ] = n * Var[F; μ] := by
    have := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => F) fun _ => hF
    rw [this]; simp
  have i : ∫ x, (∑ l : Fin n, fun x : Fin n → E => F (x l)) x ∂(Measure.pi fun _ : Fin n => μ) = n * ∫ y, F y ∂μ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun l _ => (m l).integrable one_le_two]
    have (l : Fin n) : ∫ x : Fin n → E, F (x l) ∂(Measure.pi fun _ : Fin n => μ) = ∫ y, F y ∂μ := by
      have a := integral_map (μ := Measure.pi fun _ : Fin n => μ) (measurable_pi_apply l).aemeasurable (f := F) mF.aestronglyMeasurable
      rw [(measurePreserving_eval (fun _ : Fin n => μ) l).map_eq] at a
      exact a.symm
    simp [this]
  have := meas_ge_le_variance_div_sq M hc
  rw [v, i] at this
  simpa only [Finset.sum_apply] using this

/-- One row: its seed and its first fresh Gaussian entries. -/
def lane (p : ℕ) {n d : ℕ} (q : (Fin n → Y) × (ℕ → (Fin d → ℝ) × (Fin n → ℝ))) (l : Fin n) : Y × (Fin p → ℝ) := (q.1 l, fun k => (q.2 k).2 l)

theorem zip_law (ν : Measure Y) [IsProbabilityMeasure ν] (n d : ℕ) : MeasurePreserving (fun q : (Fin n → Y) × (Fin n → Fin d → ℝ) => fun l => (q.1 l, q.2 l)) ((Measure.pi fun _ => ν).prod (datalaw n d)) (rowlaw ν n d) :=
  (measurePreserving_arrowProdEquivProdArrow Y (Fin d → ℝ) (Fin n) (fun _ => ν) fun _ => gauss (Fin d)).symm

theorem lane_law (ν : Measure Y) [IsProbabilityMeasure ν] (p n d : ℕ) : MeasurePreserving (lane (Y := Y) p) ((Measure.pi fun _ : Fin n => ν).prod (noise (Fin n) (Fin d))) (rowlaw ν n p) :=
  (zip_law ν n p).comp ((MeasurePreserving.id _).prod (cols_law p))

/-- **Means over the rows converge.** -/
theorem fair_limit (ν : Measure Y) [IsProbabilityMeasure ν] {F : Y × (Fin p → ℝ) → ℝ} (mF : Measurable F) (hF : MemLp F 2 (ν.prod (gauss (Fin p)))) {n d : ℕ → ℕ} {c : ℕ → ℝ} (c0 : ∀ᶠ k in atTop, 0 < c k) (hc : Tendsto (fun k => (n k : ℝ) / c k ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) {q | c k ≤ |∑ l, F (lane p q l) - n k * ∫ y, F y ∂ν.prod (gauss (Fin p))|}) atTop (𝓝 0) := by
  have lim := (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hc.mul_const Var[F; ν.prod (gauss (Fin p))] : Tendsto (fun k => (n k : ℝ) / c k ^ 2 * Var[F; ν.prod (gauss (Fin p))]) atTop (𝓝 0))
  rw [ENNReal.ofReal_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [c0] with k hk
  have m : MeasurableSet {x : Fin (n k) → Y × (Fin p → ℝ) | c k ≤ |∑ l, F (x l) - n k * ∫ y, F y ∂ν.prod (gauss (Fin p))|} :=
    measurableSet_le measurable_const ((Finset.measurable_sum _ fun l _ => mF.comp (measurable_pi_apply l)).sub_const _).abs
  have := (lane_law ν p (n k) (d k)).measure_preimage m.nullMeasurableSet
  refine this.le.trans ((cheb (ν.prod (gauss (Fin p))) mF hF (n k) hk).trans (le_of_eq ?_))
  simp only [Function.comp]; congr 1; ring

/-- A limit along all sequences is uniform. -/
theorem uniform_of_seq {ι : ℕ → Type*} [∀ k, Nonempty (ι k)] {A : ∀ k, ι k → ℝ} (h : ∀ ω : ∀ k, ι k, Tendsto (fun k => A k (ω k)) atTop (𝓝 0)) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ k in atTop, ∀ i, A k i ≤ θ := by
  classical
  by_contra c
  rw [not_eventually] at c
  let ω : ∀ k, ι k := fun k => if hk : ∃ i, θ < A k i then hk.choose else Classical.arbitrary _
  obtain ⟨k, hk, hk'⟩ := (c.and_eventually ((h ω).eventually_lt_const hθ)).exists
  push Not at hk
  have : ω k = hk.choose := dif_pos hk
  rw [this] at hk'
  exact absurd hk.choose_spec (not_lt.mpr hk'.le)
end GaussianCenters
#print axioms GaussianCenters.fair_limit
