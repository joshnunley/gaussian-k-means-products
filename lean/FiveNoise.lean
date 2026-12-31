import FivePaths
/-! **Existence of Gaussian fields with continuous paths.** For a Lipschitz map `φ` from a finite dimensional space to a Hilbert space there is,
on every compact set of parameters, a centered Gaussian field with continuous paths and covariance `⟪φ a, φ b⟫`.
It is the sum of the coordinates of `φ` times independent standard normal variables, which converges in mean in the uniform norm. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {ι : Type}

/-- Independent standard normal variables with any index set. -/
abbrev noise (ι : Type) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

theorem noise_eval (i : ι) : MeasurePreserving (fun g : ι → ℝ => g i) (noise ι) (gaussianReal 0 1) := measurePreserving_eval_infinitePi (fun _ : ι => gaussianReal 0 1) i

theorem noise_two (i : ι) : MemLp (fun g : ι → ℝ => g i) 2 (noise ι) := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (noise_eval i)

theorem noise_ind : iIndepFun (fun i (g : ι → ℝ) => g i) (noise ι) := iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x) fun _ => measurable_id

theorem noise_mgf (i : ι) : HasSubgaussianMGF (fun g : ι → ℝ => g i) 1 (noise ι) where
  integrable_exp_mul t := (noise_eval i).integrable_comp_of_integrable (g := fun x : ℝ => Real.exp (t * x)) (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
  mgf_le t := by
    have a : mgf (fun g : ι → ℝ => g i) (noise ι) t = mgf id (gaussianReal 0 1) t := by
      rw [mgf, mgf, ← (noise_eval i).map_eq, integral_map (noise_eval i).measurable.aemeasurable (by fun_prop)]; rfl
    rw [a, mgf_id_gaussianReal]
    simp

/-- Finite combinations have Gaussian tails. -/
theorem comb_mgf (s : Finset ι) (c : ι → ℝ) {v : ℝ≥0} (hv : ∑ i ∈ s, c i ^ 2 ≤ v) : HasSubgaussianMGF (fun g : ι → ℝ => ∑ i ∈ s, c i * g i) v (noise ι) := by
  have ind : iIndepFun (fun i (g : ι → ℝ) => c i * g i) (noise ι) := noise_ind.comp (fun i x => c i * x) fun i => measurable_const_mul _
  have a := HasSubgaussianMGF.sum_of_iIndepFun ind (s := s) (c := fun i => ⟨c i ^ 2, sq_nonneg _⟩ * 1) fun i _ => (noise_mgf i).const_mul (c i)
  refine ⟨a.integrable_exp_mul, fun t => (a.mgf_le t).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by norm_num)))⟩
  rw [NNReal.coe_sum]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans_le hv
  exact mul_one (c i ^ 2)

theorem comb_char (s : Finset ι) (c : ι → ℝ) : ∫ g : ι → ℝ, Complex.exp ((∑ i ∈ s, c i * g i : ℝ) * Complex.I) ∂noise ι = Complex.exp (-((∑ i ∈ s, c i ^ 2 : ℝ) : ℂ) / 2) := by
  classical
  have ind : iIndepFun (fun i (g : ι → ℝ) => c i * g i) (noise ι) := noise_ind.comp (fun i x => c i * x) fun i => measurable_const_mul _
  have m (i : ι) : Measurable fun g : ι → ℝ => c i * g i := (measurable_pi_apply i).const_mul _
  have a := iIndepFun.charFun_map_fun_finsetSum_eq_prod (s := s) (X := fun i (g : ι → ℝ) => c i * g i) (fun i _ => (m i).aemeasurable) (ind.restrict _)
  have b := congrFun a 1
  rw [charFun_apply_real, integral_map (Finset.measurable_fun_sum _ fun i _ => m i).aemeasurable (by fun_prop)] at b
  simp only [Complex.ofReal_one, one_mul] at b
  refine b.trans ?_
  rw [Finset.prod_apply]
  have q (i : ι) : charFun ((noise ι).map fun g => c i * g i) 1 = Complex.exp (-((c i ^ 2 : ℝ) : ℂ) / 2) := by
    rw [charFun_map_mul_comp (measurable_pi_apply i).aemeasurable, mul_one, (noise_eval i).map_eq, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp only [q]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem comb_two (s : Finset ι) (c : ι → ℝ) : MemLp (fun g : ι → ℝ => ∑ i ∈ s, c i * g i) 2 (noise ι) := memLp_finsetSum _ fun i _ => (noise_two i).const_mul _

theorem comb_sq (s : Finset ι) (c : ι → ℝ) : ∫ g : ι → ℝ, (∑ i ∈ s, c i * g i) ^ 2 ∂noise ι = ∑ i ∈ s, c i ^ 2 := by
  have m0 (i : ι) : ∫ g : ι → ℝ, g i ∂noise ι = 0 := by
    have := (noise_eval i).map_eq
    have a := integral_map (μ := noise ι) (noise_eval i).measurable.aemeasurable (f := fun x : ℝ => x) aestronglyMeasurable_id
    rw [this, integral_id_gaussianReal] at a; exact a.symm
  have z : ∫ g : ι → ℝ, ∑ i ∈ s, c i * g i ∂noise ι = 0 := by
    rw [integral_finsetSum _ fun i _ => ((noise_two i).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, m0, mul_zero]
  have ind : iIndepFun (fun i (g : ι → ℝ) => c i * g i) (noise ι) := noise_ind.comp (fun i x => c i * x) fun i => measurable_const_mul _
  have v := IndepFun.variance_sum (s := s) (X := fun i (g : ι → ℝ) => c i * g i) (fun i _ => (noise_two i).const_mul _) fun i _ j _ ne => ind.indepFun ne
  have e : (∑ i ∈ s, fun g : ι → ℝ => c i * g i) = fun g => ∑ i ∈ s, c i * g i := by funext g; rw [Finset.sum_apply]
  rw [e, variance_of_integral_eq_zero (comb_two s c).aestronglyMeasurable.aemeasurable z] at v
  refine v.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [variance_const_mul, variance_of_integral_eq_zero (noise_two i).aestronglyMeasurable.aemeasurable (m0 i)]
  have w := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal, ← (noise_eval i).map_eq, integral_map (noise_eval i).measurable.aemeasurable (by fun_prop)] at w
  have w' : ∫ g : ι → ℝ, g i ^ 2 ∂noise ι = 1 := by simpa using w
  rw [w', mul_one]

theorem comb_abs (s : Finset ι) (c : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (hc : ∑ i ∈ s, c i ^ 2 ≤ ε ^ 2) : ∫ g : ι → ℝ, |∑ i ∈ s, c i * g i| ∂noise ι ≤ ε := by
  have a := integral_mono ((comb_two s c).integrable one_le_two).abs ((integrable_const (ε / 2)).add ((comb_two s c).integrable_sq.const_mul (1 / (2 * ε)))) fun g => by
    simp only [Pi.add_apply]
    have : |∑ i ∈ s, c i * g i| * (2 * ε) ≤ ε ^ 2 + (∑ i ∈ s, c i * g i) ^ 2 := by rw [← sq_abs (∑ i ∈ s, c i * g i)]; nlinarith [sq_nonneg (|∑ i ∈ s, c i * g i| - ε)]
    calc |∑ i ∈ s, c i * g i| = |∑ i ∈ s, c i * g i| * (2 * ε) / (2 * ε) := by field_simp
      _ ≤ (ε ^ 2 + (∑ i ∈ s, c i * g i) ^ 2) / (2 * ε) := div_le_div_of_nonneg_right this (by positivity)
      _ = _ := by field_simp
  simp only [Pi.add_apply] at a
  rw [integral_add (integrable_const _) ((comb_two s c).integrable_sq.const_mul _), integral_const_mul, comb_sq] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  refine a.trans ?_
  have : 1 / (2 * ε) * ∑ i ∈ s, c i ^ 2 ≤ 1 / (2 * ε) * ε ^ 2 := mul_le_mul_of_nonneg_left hc (by positivity)
  have e : 1 / (2 * ε) * ε ^ 2 = ε / 2 := by field_simp
  linarith
end GaussianCenters
#print axioms GaussianCenters.comb_abs
#print axioms GaussianCenters.comb_char
#print axioms GaussianCenters.comb_mgf
