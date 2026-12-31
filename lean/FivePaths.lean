import FiveCentral
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
/-! **Centered Gaussian fields with continuous paths**, and the largest score at a fixed dimension:
when the number of rows grows, `√d` times the mean of the largest score tends to the mean of the supremum of the
Gaussian field with the covariance of one row. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- A centered Gaussian field with continuous paths and covariance `c`. -/
structure GaussField {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω] (Z : T → Ω → ℝ) (P : Measure Ω) (c : T → T → ℝ) : Prop where
  gaussian : IsGaussianProcess Z P
  path : ∀ ω, Continuous fun t => Z t ω
  cen : ∀ t, ∫ ω, Z t ω ∂P = 0
  cov : ∀ s t, ∫ ω, Z s ω * Z t ω ∂P = c s t

namespace GaussField
variable {T Ω : Type*} [TopologicalSpace T] [MeasurableSpace Ω] {Z : T → Ω → ℝ} {P : Measure Ω} {c : T → T → ℝ}

theorem prob (h : GaussField Z P c) : IsProbabilityMeasure P := h.gaussian.isProbabilityMeasure

theorem sq (h : GaussField Z P c) (t : T) : MemLp (Z t) 2 P := (h.gaussian.hasGaussianLaw_eval t).memLp_two

theorem vec_law {ι : Type*} [Fintype ι] [DecidableEq ι] (h : GaussField Z P c) (x : ι → T) : HasGaussianLaw (fun ω => (toLp 2 fun i => Z (x i) ω : EuclideanSpace ℝ ι)) P := by
  have a := (h.gaussian.comp_right x).hasGaussianLaw Finset.univ
  let R : (↥(Finset.univ : Finset ι) → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj ⟨i, Finset.mem_univ i⟩
  have b := (a.map_fun R).toLp_pi 2
  exact b

/-- **The law of finitely many values.** -/
theorem law {ι : Type*} [Fintype ι] [DecidableEq ι] (h : GaussField Z P c) (x : ι → T) :
    P.map (fun ω => (toLp 2 fun i => Z (x i) ω : EuclideanSpace ℝ ι)) = multivariateGaussian 0 (Matrix.of fun i j => c (x i) (x j)) := by
  have := h.prob
  have g := h.vec_law x
  have e : (Matrix.of fun i j => c (x i) (x j)) = covs P (fun i => Z (x i)) := by ext i j; exact (h.cov _ _).symm
  have h2 (i : ι) : MemLp (Z (x i)) 2 P := h.sq _
  have : IsProbabilityMeasure (P.map (fun ω => (toLp 2 fun i => Z (x i) ω : EuclideanSpace ℝ ι))) := Measure.isProbabilityMeasure_map g.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [g.charFun_map_eq, e, charFun_multivariateGaussian (covs_pos h2)]
  have s (ω : Ω) : ⟪t, (toLp 2 fun i => Z (x i) ω : EuclideanSpace ℝ ι)⟫ = ∑ i, t i * Z (x i) ω := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [s]
  have m : ∫ ω, ∑ i, t i * Z (x i) ω ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => ((h2 i).integrable one_le_two).const_mul _]
    simp only [integral_const_mul, h.cen, mul_zero, Finset.sum_const_zero]
  rw [variance_of_integral_eq_zero (memLp_finsetSum _ fun i _ => (h2 i).const_mul _).aestronglyMeasurable.aemeasurable m, m, mix_sq h2]
  congr 1
  simp

variable [CompactSpace T] [SecondCountableTopology T] [Nonempty T]

/-- The largest of the first values along a dense sequence. -/
def firsts (Z : T → Ω → ℝ) (K : ℕ) (ω : Ω) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin (K + 1) => Z (TopologicalSpace.denseSeq T i) ω

theorem firsts_mono (Z : T → Ω → ℝ) (ω : Ω) : Monotone fun K => firsts Z K ω := fun K K' le => by
  refine Finset.sup'_le _ _ fun i _ => ?_
  exact Finset.le_sup' (fun i : Fin (K' + 1) => Z (TopologicalSpace.denseSeq T i) ω) (Finset.mem_univ ⟨i, by omega⟩)

theorem bdd (h : GaussField Z P c) (ω : Ω) : BddAbove (range fun t => Z t ω) := (isCompact_range (h.path ω)).bddAbove

theorem firsts_le (h : GaussField Z P c) (K : ℕ) (ω : Ω) : firsts Z K ω ≤ ⨆ t, Z t ω := Finset.sup'_le _ _ fun _ _ => le_ciSup (h.bdd ω) _

theorem firsts_int (h : GaussField Z P c) (K : ℕ) : Integrable (firsts Z K) P := by
  have := h.prob
  have i (t : T) : Integrable (Z t) P := (h.sq t).integrable one_le_two
  have m : AEStronglyMeasurable (firsts Z K) P := by
    have a := (h.vec_law fun i : Fin (K + 1) => TopologicalSpace.denseSeq T i).aemeasurable
    exact (max_cont.measurable.comp_aemeasurable a).aestronglyMeasurable
  refine (integrable_finsetSum Finset.univ fun j : Fin (K + 1) => fun _ => (i (TopologicalSpace.denseSeq T j)).abs).mono' m (Eventually.of_forall fun ω => ?_)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i : Fin (K + 1) => Z (TopologicalSpace.denseSeq T i) ω
  rw [Real.norm_eq_abs, firsts, hj]
  exact Finset.single_le_sum (f := fun i : Fin (K + 1) => |Z (TopologicalSpace.denseSeq T i) ω|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem firsts_lim (h : GaussField Z P c) (ω : Ω) : Tendsto (fun K => firsts Z K ω) atTop (𝓝 (⨆ t, Z t ω)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun K => (h.firsts_le K ω).trans_lt ha⟩
  obtain ⟨t, ht⟩ := exists_lt_of_lt_ciSup ha
  obtain ⟨K, hK⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_mem_open (isOpen_lt continuous_const (h.path ω)) ⟨t, ht⟩
  filter_upwards [eventually_ge_atTop K] with K' le
  exact lt_of_lt_of_le hK (Finset.le_sup' (fun i : Fin (K' + 1) => Z (TopologicalSpace.denseSeq T i) ω) (Finset.mem_univ ⟨K, by omega⟩))

/-- The mean of the supremum is the limit of the means over finite sets, once these are bounded. -/
theorem sup_int (h : GaussField Z P c) {B : ℝ} (b : ∀ K, ∫ ω, firsts Z K ω ∂P ≤ B) : Integrable (fun ω => ⨆ t, Z t ω) P := by
  have i := h.firsts_int
  have j : Integrable (fun ω => (⨆ t, Z t ω) - firsts Z 0 ω) P := by
    have g1 (K : ℕ) : AEStronglyMeasurable (fun ω => firsts Z K ω - firsts Z 0 ω) P := ((i K).sub (i 0)).aestronglyMeasurable
    have g2 : ∀ᵐ ω ∂P, Tendsto (fun K => firsts Z K ω - firsts Z 0 ω) atTop (𝓝 ((⨆ t, Z t ω) - firsts Z 0 ω)) := Eventually.of_forall fun ω => (h.firsts_lim ω).sub_const _
    refine memLp_one_iff_integrable.mp ⟨aestronglyMeasurable_of_tendsto_ae _ g1 g2, lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm g1 _ g2) (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B - ∫ ω, firsts Z 0 ω ∂P)))⟩
    simp only [eLpNorm_one_eq_lintegral_enorm]
    refine liminf_le_of_le (by isBoundedDefault) fun a ha => ?_
    obtain ⟨K, hK⟩ := ha.exists
    refine hK.trans ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (f := fun ω => firsts Z K ω - firsts Z 0 ω) ((i K).sub (i 0))]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ∫ ω, ‖firsts Z K ω - firsts Z 0 ω‖ ∂P = ∫ ω, (firsts Z K ω - firsts Z 0 ω) ∂P := integral_congr_ae (Eventually.of_forall fun ω => by
      change ‖_‖ = _
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (firsts_mono Z ω (Nat.zero_le K)))])
    refine this.trans_le ?_
    rw [integral_sub (i K) (i 0)]
    linarith [b K]
  refine (j.add (i 0)).congr (Eventually.of_forall fun ω => ?_)
  simp

theorem firsts_mean (h : GaussField Z P c) {B : ℝ} (b : ∀ K, ∫ ω, firsts Z K ω ∂P ≤ B) : Tendsto (fun K => ∫ ω, firsts Z K ω ∂P) atTop (𝓝 (∫ ω, ⨆ t, Z t ω ∂P)) :=
  integral_tendsto_of_tendsto_of_monotone h.firsts_int (h.sup_int b) (Eventually.of_forall (firsts_mono Z)) (Eventually.of_forall h.firsts_lim)

theorem firsts_law (h : GaussField Z P c) (K : ℕ) : ∫ ω, firsts Z K ω ∂P =
    ∫ x : EuclideanSpace ℝ (Fin (K + 1)), Finset.univ.sup' Finset.univ_nonempty x.ofLp ∂multivariateGaussian 0 (Matrix.of fun i j : Fin (K + 1) => c (TopologicalSpace.denseSeq T i) (TopologicalSpace.denseSeq T j)) := by
  rw [← h.law fun i : Fin (K + 1) => TopologicalSpace.denseSeq T i.val, integral_map (h.vec_law fun i : Fin (K + 1) => TopologicalSpace.denseSeq T i.val).aemeasurable max_cont.measurable.aestronglyMeasurable]
  rfl

/-- **Comparison with finitely many approximating sums.** -/
theorem sup_limit (h : GaussField Z P c) {a : ℕ → ℝ} (lo : ∀ K, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∫ ω, firsts Z K ω ∂P - ε ≤ a n) (up : ∀ ε > (0:ℝ), ∃ K, ∀ᶠ n in atTop, a n ≤ ∫ ω, firsts Z K ω ∂P + ε) :
    Integrable (fun ω => ⨆ t, Z t ω) P ∧ Tendsto a atTop (𝓝 (∫ ω, ⨆ t, Z t ω ∂P)) := by
  have b : ∃ B, ∀ K, ∫ ω, firsts Z K ω ∂P ≤ B := by
    obtain ⟨K1, h1⟩ := up 1 one_pos
    refine ⟨∫ ω, firsts Z K1 ω ∂P + 2, fun K => ?_⟩
    obtain ⟨n, h2, h3⟩ := ((lo K 1 one_pos).and h1).exists
    linarith
  obtain ⟨B, hB⟩ := b
  have t := h.firsts_mean hB
  have si := h.sup_int hB
  refine ⟨si, tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨K, hK⟩ := (t.eventually_const_lt hx).exists
    filter_upwards [lo K ((∫ ω, firsts Z K ω ∂P - x) / 2) (by linarith)] with n hn
    linarith
  · obtain ⟨K, hK⟩ := up ((x - ∫ ω, ⨆ t, Z t ω ∂P) / 2) (by linarith)
    filter_upwards [hK] with n hn
    have := integral_mono (h.firsts_int K) si (h.firsts_le K)
    linarith
end GaussField
end GaussianCenters
#print axioms GaussianCenters.GaussField.sup_limit
