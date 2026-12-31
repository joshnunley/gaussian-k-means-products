import FiveGrown
/-! **Existence of Gaussian fields with continuous paths**: the sum of the series and its law. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
universe u
variable {ι : Type}

section banach
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem shot_int (v : G) (i : ι) : Integrable (fun g : ι → ℝ => g i • v) (noise ι) := ((noise_two i).integrable one_le_two).smul_const v

theorem shots_int (ψ : ι → G) (s : Finset ι) : Integrable (fun g : ι → ℝ => ∑ i ∈ s, g i • ψ i) (noise ι) := integrable_finsetSum s fun i _ => shot_int (ψ i) i

theorem sum_toL1 (ψ : ι → G) (s : Finset ι) :
    ∑ i ∈ s, (shot_int (ψ i) i).toL1 (fun g : ι → ℝ => g i • ψ i) = (shots_int ψ s).toL1 (fun g : ι → ℝ => ∑ i ∈ s, g i • ψ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Integrable.toL1_zero _).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ih, ← Integrable.toL1_add]
    refine (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (Eventually.of_forall fun g => ?_)
    simp only [Pi.add_apply]
    rw [Finset.sum_insert hi]

/-- The sum of the series in mean. -/
theorem series_sum (ψ : ι → G) (small : ∀ ε > (0:ℝ), ∃ s : Finset ι, ∀ t, Disjoint t s → ∫ g, ‖∑ i ∈ t, g i • ψ i‖ ∂noise ι ≤ ε) :
    ∃ Z : (ι → ℝ) → G, StronglyMeasurable Z ∧ Integrable Z (noise ι) ∧ Tendsto (fun s : Finset ι => ∫ g, ‖(∑ i ∈ s, g i • ψ i) - Z g‖ ∂noise ι) atTop (𝓝 0) := by
  have sm : Summable fun i => (shot_int (ψ i) i).toL1 (fun g : ι → ℝ => g i • ψ i) := by
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := small (ε / 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    rw [sum_toL1 ψ t, L1.norm_of_fun_eq_integral_norm]
    exact (hs t ht).trans_lt (by linarith)
  obtain ⟨F, hF⟩ := sm
  refine ⟨F, Lp.stronglyMeasurable F, L1.integrable_coeFn F, ?_⟩
  refine (tendsto_iff_norm_sub_tendsto_zero.mp hF).congr fun s => ?_
  rw [sum_toL1 ψ s, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((shots_int ψ s).toL1 (fun g : ι → ℝ => ∑ i ∈ s, g i • ψ i)) F, (shots_int ψ s).coeFn_toL1] with g h1 h2
  rw [h1, Pi.sub_apply, h2]
end banach

variable {T : Type u} [TopologicalSpace T] [CompactSpace T] {ψ : ι → C(T, ℝ)}

theorem exp_near (a b : ℝ) : ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) = Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

variable {κ : Type*} [Fintype κ]

theorem line_near (x : κ → T) (t : κ → ℝ) (f f' : C(T, ℝ)) : |∑ k, t k * f (x k) - ∑ k, t k * f' (x k)| ≤ (∑ k, |t k|) * ‖f - f'‖ := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (f - f') (x k)) (abs_nonneg _)

theorem line_cont (x : κ → T) (t : κ → ℝ) : Continuous fun f : C(T, ℝ) => Complex.exp ((∑ k, t k * f (x k) : ℝ) * Complex.I) := by
  have c : Continuous fun f : C(T, ℝ) => ∑ k, t k * f (x k) := continuous_finsetSum _ fun k _ => continuous_const.mul (ContinuousMap.evalCLM ℝ (x k)).continuous
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp c).mul continuous_const)

theorem wave_int {f : (ι → ℝ) → C(T, ℝ)} (hf : AEStronglyMeasurable f (noise ι)) (x : κ → T) (t : κ → ℝ) : Integrable (fun g => Complex.exp ((∑ k, t k * f g (x k) : ℝ) * Complex.I)) (noise ι) :=
  (integrable_const (1:ℝ)).mono' ((line_cont x t).comp_aestronglyMeasurable hf) (Eventually.of_forall fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

theorem block_line (x : κ → T) (t : κ → ℝ) (s : Finset ι) (g : ι → ℝ) : ∑ k, t k * (∑ i ∈ s, g i • ψ i) (x k) = ∑ i ∈ s, (∑ k, t k * ψ i (x k)) * g i := by
  simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- The characteristic function of the values. -/
theorem series_char {Z : (ι → ℝ) → C(T, ℝ)} (iZ : Integrable Z (noise ι)) (lim : Tendsto (fun s : Finset ι => ∫ g, ‖(∑ i ∈ s, g i • ψ i) - Z g‖ ∂noise ι) atTop (𝓝 0))
    (x : κ → T) (t : κ → ℝ) {v : ℝ} (hv : HasSum (fun i => (∑ k, t k * ψ i (x k)) ^ 2) v) :
    ∫ g, Complex.exp ((∑ k, t k * Z g (x k) : ℝ) * Complex.I) ∂noise ι = Complex.exp (-(v : ℂ) / 2) := by
  have c1 : Tendsto (fun s : Finset ι => ∫ g : ι → ℝ, Complex.exp ((∑ k, t k * (∑ i ∈ s, g i • ψ i) (x k) : ℝ) * Complex.I) ∂noise ι) atTop (𝓝 (Complex.exp (-(v : ℂ) / 2))) := by
    simp only [block_line, comb_char]
    have c : Continuous fun v : ℝ => Complex.exp (-(v : ℂ) / 2) := by fun_prop
    exact (c.tendsto _).comp hv
  have c2 : Tendsto (fun s : Finset ι => ∫ g : ι → ℝ, Complex.exp ((∑ k, t k * (∑ i ∈ s, g i • ψ i) (x k) : ℝ) * Complex.I) ∂noise ι) atTop (𝓝 (∫ g, Complex.exp ((∑ k, t k * Z g (x k) : ℝ) * Complex.I) ∂noise ι)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have u := lim.const_mul (∑ k, |t k|)
    rw [mul_zero] at u
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) u
    rw [← integral_sub (wave_int (shots_int ψ s).aestronglyMeasurable x t) (wave_int iZ.aestronglyMeasurable x t), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((shots_int ψ s).sub iZ).norm.const_mul _) (Eventually.of_forall fun g => ?_)
    exact (exp_near _ _).trans (line_near x t _ _)
  exact tendsto_nhds_unique c2 c1

section field
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem grams_quad (h : κ → H) (t : κ → ℝ) : t ⬝ᵥ (Matrix.of fun k l => ⟪h k, h l⟫ : Matrix κ κ ℝ) *ᵥ t = ‖∑ k, t k • h k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_sum, mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_left, real_inner_smul_right, of_apply]; ring

theorem grams_pos (h : κ → H) : (Matrix.of fun k l => ⟪h k, h l⟫ : Matrix κ κ ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext k l; simp only [conjTranspose_apply, star_trivial, of_apply, real_inner_comm]) fun t => ?_
  rw [star_trivial, grams_quad]; exact sq_nonneg _

theorem eval_meas {Z : (ι → ℝ) → C(T, ℝ)} (iZ : Integrable Z (noise ι)) (x : κ → T) : AEMeasurable (fun g => (toLp 2 fun k => Z g (x k) : EuclideanSpace ℝ κ)) (noise ι) :=
  (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_pi_lambda _ fun k => ((ContinuousMap.evalCLM ℝ (x k)).continuous.comp_aestronglyMeasurable iZ.aestronglyMeasurable).aemeasurable)

/-- The law of finitely many values. -/
theorem series_law [DecidableEq κ] {Z : (ι → ℝ) → C(T, ℝ)} (iZ : Integrable Z (noise ι)) (q : T → H)
    (ch : ∀ (x : κ → T) (t : κ → ℝ), ∫ g, Complex.exp ((∑ k, t k * Z g (x k) : ℝ) * Complex.I) ∂noise ι = Complex.exp (-((‖∑ k, t k • q (x k)‖ ^ 2 : ℝ) : ℂ) / 2)) (x : κ → T) :
    (noise ι).map (fun g => (toLp 2 fun k => Z g (x k) : EuclideanSpace ℝ κ)) = multivariateGaussian 0 (Matrix.of fun k l => ⟪q (x k), q (x l)⟫) := by
  have m := eval_meas iZ x
  have := Measure.isProbabilityMeasure_map m
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian (grams_pos fun k => q (x k)), grams_quad (fun k => q (x k)), charFun_apply, integral_map m (by fun_prop)]
  have e (g : ι → ℝ) : ⟪(toLp 2 fun k => Z g (x k) : EuclideanSpace ℝ κ), t⟫ = ∑ k, t k * Z g (x k) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ => by simp
  simp only [e]
  refine (ch x t.ofLp).trans ?_
  congr 1
  simp [neg_div]
end field

/-- A field whose finite dimensional laws are centered Gaussian. -/
theorem field_of_laws {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : T → Ω → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (q : T → H) (path : ∀ ω, Continuous fun t => Z t ω)
    (mZ : ∀ t, AEMeasurable (Z t) P) (law : ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (x : κ → T), P.map (fun ω => (toLp 2 fun k => Z (x k) ω : EuclideanSpace ℝ κ)) = multivariateGaussian 0 (Matrix.of fun k l => ⟪q (x k), q (x l)⟫)) :
    GaussField Z P fun s t => ⟪q s, q t⟫ := by
  classical
  have two (κ : Type u) [Fintype κ] [DecidableEq κ] (x : κ → T) (k l : κ) : ∫ ω, Z (x k) ω ∂P = 0 ∧ ∫ ω, Z (x k) ω * Z (x l) ω ∂P = ⟪q (x k), q (x l)⟫ := by
    have ps := grams_pos fun k => q (x k)
    have m : AEMeasurable (fun ω => (toLp 2 fun k => Z (x k) ω : EuclideanSpace ℝ κ)) P := (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable (aemeasurable_pi_lambda _ fun k => mZ (x k))
    set μ := multivariateGaussian (0 : EuclideanSpace ℝ κ) (Matrix.of fun k l => ⟪q (x k), q (x l)⟫) with hμ
    have z (k : κ) : ∫ y : EuclideanSpace ℝ κ, y k ∂μ = 0 := by
      have q := measurePreserving_eval_multivariateGaussian (μ := 0) ps (i := k)
      have c := integral_map (μ := μ) (f := fun x : ℝ => x) q.measurable.aemeasurable aestronglyMeasurable_id
      rw [q.map_eq, integral_id_gaussianReal] at c
      exact c.symm
    have l2 (k : κ) : MemLp (fun y : EuclideanSpace ℝ κ => y k) 2 μ := (IsGaussian.memLp_two_id (μ := μ)).eval_piLp k
    constructor
    · have a := integral_map (f := fun y : EuclideanSpace ℝ κ => y k) m (by fun_prop)
      rw [law κ x] at a
      exact a.symm.trans (z k)
    · have a := integral_map (f := fun y : EuclideanSpace ℝ κ => y k * y l) m (by fun_prop)
      rw [law κ x] at a
      have c := covariance_eval_multivariateGaussian (μ := 0) ps k l
      rw [covariance_eq_sub (l2 k) (l2 l), z, zero_mul, sub_zero] at c
      exact a.symm.trans c
  refine ⟨⟨fun I => ?_⟩, path, fun t => ?_, fun s t => ?_⟩
  · have a : HasGaussianLaw (fun ω => (toLp 2 fun k : I => Z k.1 ω : EuclideanSpace ℝ I)) P := ⟨by have q := law I fun k : I => k.1; rw [q]; infer_instance⟩
    exact a.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ fun _ : I => ℝ)
  · exact (two ({t} : Finset T) (fun k => k.1) ⟨t, by simp⟩ ⟨t, by simp⟩).1
  · exact (two ({s, t} : Finset T) (fun k => k.1) ⟨s, by simp⟩ ⟨t, by simp⟩).2

section final
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {φ : E → H} {p : T → E} {K : ℝ}

/-- **Existence.** -/
theorem exists_field (K0 : 0 < K) (hK : ∀ x y, ‖φ x - φ y‖ ≤ K * ‖x - y‖) (hφ : Continuous φ) (hp : Continuous p) (h1 : ∀ t, ‖p t‖ ≤ 1) (hE : 0 < Module.finrank ℝ E) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : T → Ω → ℝ), (∀ t, Measurable (Z t)) ∧ GaussField Z P fun s t => ⟪φ (p s), φ (p t)⟫ := by
  obtain ⟨J, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨Z, sZ, iZ, lim⟩ := series_sum (wavelet b φ hφ p hp) fun ε hε => block_small K0 hK hφ hp h1 hE hε
  refine ⟨J → ℝ, inferInstance, noise J, inferInstance, fun t g => Z g t, fun t => ((ContinuousMap.evalCLM ℝ t).continuous.comp_stronglyMeasurable sZ).measurable, field_of_laws (fun t => φ (p t)) (fun g => (Z g).continuous) (fun t => ((ContinuousMap.evalCLM ℝ t).continuous.comp_aestronglyMeasurable iZ.aestronglyMeasurable).aemeasurable) fun κ _ _ x => ?_⟩
  refine series_law iZ (fun t => φ (p t)) (fun x t => ?_) x
  refine series_char iZ lim x t ?_
  have a := parseval b (∑ k, t k • φ (p (x k)))
  simp only [inner_sum, inner_smul_right] at a
  exact a
end final
end GaussianCenters
#print axioms GaussianCenters.exists_field
