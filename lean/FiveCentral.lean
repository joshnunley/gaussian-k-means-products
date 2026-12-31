import FiveCap
import Mathlib.Probability.CentralLimitTheorem
/-! **The central limit theorem for finitely many normalized sums**, and for the mean of the largest of them. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- Weak convergence with bounded second moments gives convergence of the mean. -/
theorem soft_limit {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {μs : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E} (h : Tendsto μs atTop (𝓝 μ₀))
    {Φ : E → ℝ} (c : Continuous Φ) {B : ℝ} (i : ∀ n, Integrable (fun x => Φ x ^ 2) (μs n : Measure E)) (b : ∀ n, ∫ x, Φ x ^ 2 ∂(μs n : Measure E) ≤ B)
    (i0 : Integrable (fun x => Φ x ^ 2) (μ₀ : Measure E)) (b0 : ∫ x, Φ x ^ 2 ∂(μ₀ : Measure E) ≤ B) :
    Tendsto (fun n => ∫ x, Φ x ∂(μs n : Measure E)) atTop (𝓝 (∫ x, Φ x ∂(μ₀ : Measure E))) := by
  have B0 : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans b0
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := 3 * B / ε + 1 with hM
  have M0 : 0 < M := by positivity
  have MB : B / M < ε / 3 := by
    rw [div_lt_iff₀ M0, hM]; field_simp; linarith
  let g : BoundedContinuousFunction E ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-M) (min (Φ x) M)) (by fun_prop) M fun x => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have near (x : E) : |Φ x - g x| ≤ Φ x ^ 2 / M := by
    change |Φ x - max (-M) (min (Φ x) M)| ≤ _
    rw [le_div_iff₀ M0]
    rcases le_total (Φ x) M with u | u
    · rcases le_total (-M) (Φ x) with v | v
      · rw [min_eq_left u, max_eq_right v, sub_self, abs_zero, zero_mul]; positivity
      · rw [min_eq_left u, max_eq_left v, abs_of_nonpos (by linarith)]; nlinarith
    · rw [min_eq_right u, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
  have cut (μ : Measure E) [IsProbabilityMeasure μ] (i : Integrable (fun x => Φ x ^ 2) μ) (b : ∫ x, Φ x ^ 2 ∂μ ≤ B) : |∫ x, Φ x ∂μ - ∫ x, g x ∂μ| < ε / 3 := by
    have iΦ : Integrable Φ μ := by
      refine ((integrable_const (1:ℝ)).add i).mono' c.measurable.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|Φ x| - 1), sq_abs (Φ x), abs_nonneg (Φ x)]
    rw [← integral_sub iΦ (g.integrable μ)]
    refine (abs_integral_le_integral_abs).trans_lt (lt_of_le_of_lt ?_ MB)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (i.div_const M) (Eventually.of_forall near)).trans ?_
    rw [integral_div]; exact div_le_div_of_nonneg_right b M0.le
  have w := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) g
  rw [Metric.tendsto_atTop] at w
  obtain ⟨N, hN⟩ := w (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have a1 := cut _ (i n) (b n)
  have a2 := cut _ i0 b0
  have a3 := hN n hn
  rw [Real.dist_eq] at a3 ⊢
  rw [abs_lt] at *
  constructor <;> linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] [DecidableEq ι] {φ : ι → X → ℝ}

/-- The normalized sums. -/
def heap (φ : ι → X → ℝ) (n : ℕ) (z : Fin n → X) : EuclideanSpace ℝ ι := toLp 2 fun i => (√(n:ℝ))⁻¹ * ∑ l, φ i (z l)

/-- The covariances of centered variables. -/
def covs (μ : Measure X) (φ : ι → X → ℝ) : Matrix ι ι ℝ := fun i j => ∫ x, φ i x * φ j x ∂μ

theorem mix_sq (h2 : ∀ i, MemLp (φ i) 2 μ) (t : ι → ℝ) : ∫ x, (∑ i, t i * φ i x) ^ 2 ∂μ = t ⬝ᵥ covs μ φ *ᵥ t := by
  have i2 (i j : ι) : Integrable (fun x => φ i x * φ j x) μ := (h2 i).integrable_mul (h2 j)
  have e (x : X) : (∑ i, t i * φ i x) ^ 2 = ∑ i, ∑ j, t i * (t j * (φ i x * φ j x)) := by
    rw [sq, Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ((i2 i j).const_mul _).const_mul _]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((i2 i j).const_mul _).const_mul _, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, covs]; ring

theorem covs_pos (h2 : ∀ i, MemLp (φ i) 2 μ) : (covs μ φ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · ext i j; simp only [conjTranspose_apply, star_trivial, covs, mul_comm]
  · rw [star_trivial, ← mix_sq h2]; exact integral_nonneg fun _ => sq_nonneg _

theorem pow_limit {ψ : X → ℝ} (m : Measurable ψ) (cen : ∫ x, ψ x ∂μ = 0) (h2 : MemLp ψ 2 μ) :
    Tendsto (fun n : ℕ => (charFun (μ.map ψ) (√(n:ℝ))⁻¹) ^ n) atTop (𝓝 (Complex.exp (-((∫ x, ψ x ^ 2 ∂μ : ℝ) : ℂ) / 2))) := by
  set v := ∫ x, ψ x ^ 2 ∂μ with hv
  have v0 : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  rcases v0.eq_or_lt with e | p
  · have z : ψ =ᵐ[μ] 0 := by
      have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (ψ x)) h2.integrable_sq).mp e.symm
      filter_upwards [this] with x hx
      exact pow_eq_zero_iff two_ne_zero |>.mp hx
    have c : ∀ s, charFun (μ.map ψ) s = 1 := fun s => by
      rw [Measure.map_congr z, charFun_apply, integral_map measurable_zero.aemeasurable (by fun_prop)]
      simp
    simp only [c, one_pow, ← e]
    simp
  · have sv := Real.sqrt_pos.mpr p
    have k := tendsto_charFun_inv_sqrt_mul_pow (P := μ) (X := fun x => ψ x / √v) (m.div_const _).aemeasurable (by simp only [integral_div, cen, zero_div]) (by
      simp only [Pi.pow_apply, div_pow, integral_div, Real.sq_sqrt v0]; exact div_self p.ne') √v
    have e (s : ℝ) : charFun (μ.map fun x => ψ x / √v) (s * √v) = charFun (μ.map ψ) s := by
      rw [charFun_apply_real, charFun_apply_real, integral_map (m.div_const _).aemeasurable (by fun_prop), integral_map m.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      congr 2
      push_cast
      have : (√v : ℂ) ≠ 0 := by exact_mod_cast sv.ne'
      field_simp
    simp only [e] at k
    refine k.trans_eq ?_
    congr 3
    rw [← Complex.ofReal_pow, Real.sq_sqrt v0]

theorem heap_meas (m : ∀ i, Measurable (φ i)) (n : ℕ) : Measurable (heap φ n) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i => (Finset.measurable_fun_sum _ fun l _ => (m i).comp (measurable_pi_apply l)).const_mul _)

theorem heap_char (m : ∀ i, Measurable (φ i)) (n : ℕ) (t : EuclideanSpace ℝ ι) :
    charFun ((Measure.pi fun _ : Fin n => μ).map (heap φ n)) t = (charFun (μ.map fun x => ∑ i, t i * φ i x) (√(n:ℝ))⁻¹) ^ n := by
  have ms : Measurable fun x => ∑ i, t i * φ i x := Finset.measurable_fun_sum _ fun i _ => (m i).const_mul _
  rw [charFun_apply, integral_map (heap_meas m n).aemeasurable (by fun_prop), charFun_apply_real, integral_map ms.aemeasurable (by fun_prop)]
  have e (z : Fin n → X) : Complex.exp (⟪heap φ n z, t⟫ * Complex.I) = ∏ l, Complex.exp ((√(n:ℝ))⁻¹ * (∑ i, t i * φ i (z l) : ℝ) * Complex.I) := by
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]
    congr 1
    rw [PiLp.inner_apply]
    simp only [heap, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => fun x => Complex.exp ((√(n:ℝ))⁻¹ * (∑ i, t i * φ i x : ℝ) * Complex.I)), Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The multivariate central limit theorem.** -/
theorem heap_limit (m : ∀ i, Measurable (φ i)) (h2 : ∀ i, MemLp (φ i) 2 μ) (cen : ∀ i, ∫ x, φ i x ∂μ = 0) :
    Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ ι)) (fun n : ℕ => ⟨(Measure.pi fun _ : Fin n => μ).map (heap φ n), Measure.isProbabilityMeasure_map (heap_meas m n).aemeasurable⟩) atTop
      (𝓝 ⟨multivariateGaussian 0 (covs μ φ), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  change Tendsto (fun n : ℕ => charFun ((Measure.pi fun _ : Fin n => μ).map (heap φ n)) t) atTop (𝓝 (charFun (multivariateGaussian 0 (covs μ φ)) t))
  simp only [heap_char m]
  have i1 (i : ι) : Integrable (φ i) μ := (h2 i).integrable one_le_two
  have k := pow_limit (μ := μ) (ψ := fun x => ∑ i, t i * φ i x) (Finset.measurable_fun_sum _ fun i _ => (m i).const_mul _)
    (by rw [integral_finsetSum _ fun i _ => (i1 i).const_mul _]; simp only [integral_const_mul, cen, mul_zero, Finset.sum_const_zero]) (memLp_finsetSum _ fun i _ => (h2 i).const_mul _)
  refine k.trans_eq ?_
  rw [mix_sq h2, charFun_multivariateGaussian (covs_pos h2)]
  congr 2
  simp [neg_div]

theorem heap_square (m : ∀ i, Measurable (φ i)) (h2 : ∀ i, MemLp (φ i) 2 μ) (cen : ∀ i, ∫ x, φ i x ∂μ = 0) (n : ℕ) :
    Integrable (fun z => ‖heap φ n z‖ ^ 2) (Measure.pi fun _ : Fin n => μ) ∧ ∫ z, ‖heap φ n z‖ ^ 2 ∂(Measure.pi fun _ : Fin n => μ) ≤ ∑ i, ∫ x, φ i x ^ 2 ∂μ := by
  have l2 (i : ι) (l : Fin n) : MemLp (fun z : Fin n → X => φ i (z l)) 2 (Measure.pi fun _ : Fin n => μ) := (h2 i).comp_measurePreserving (measurePreserving_eval _ l)
  have s2 (i : ι) : MemLp (fun z : Fin n → X => ∑ l, φ i (z l)) 2 (Measure.pi fun _ : Fin n => μ) := memLp_finsetSum _ fun l _ => l2 i l
  have e (z : Fin n → X) : ‖heap φ n z‖ ^ 2 = ∑ i, (√(n:ℝ))⁻¹ ^ 2 * (∑ l, φ i (z l)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [heap, mul_pow]
  have v (i : ι) : ∫ z : Fin n → X, (∑ l, φ i (z l)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) = n * ∫ x, φ i x ^ 2 ∂μ := by
    have a : Var[fun z : Fin n → X => ∑ l, φ i (z l); Measure.pi fun _ : Fin n => μ] = ∑ l : Fin n, Var[fun z : Fin n → X => φ i (z l); Measure.pi fun _ : Fin n => μ] := by
      have ind : iIndepFun (fun (l : Fin n) (z : Fin n → X) => φ i (z l)) (Measure.pi fun _ : Fin n => μ) := iIndepFun_pi (X := fun _ => φ i) fun _ => (m i).aemeasurable
      have := IndepFun.variance_sum (s := Finset.univ) (X := fun (l : Fin n) (z : Fin n → X) => φ i (z l)) (fun l _ => l2 i l) fun l _ l' _ ne => ind.indepFun ne
      convert this using 2
      funext z; rw [Finset.sum_apply]
    have c (l : Fin n) : ∫ z : Fin n → X, φ i (z l) ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
      exact (integral_comp_eval (μ := fun _ : Fin n => μ) (i := l) (f := φ i) (m i).aestronglyMeasurable).trans (cen i)
    have c' : ∫ z : Fin n → X, ∑ l, φ i (z l) ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
      rw [integral_finsetSum _ fun l _ => (l2 i l).integrable one_le_two]; simp only [c, Finset.sum_const_zero]
    rw [variance_of_integral_eq_zero (s2 i).aestronglyMeasurable.aemeasurable c'] at a
    refine a.trans ?_
    have q (l : Fin n) : Var[fun z : Fin n → X => φ i (z l); Measure.pi fun _ : Fin n => μ] = ∫ x, φ i x ^ 2 ∂μ := by
      rw [variance_of_integral_eq_zero (l2 i l).aestronglyMeasurable.aemeasurable (c l)]
      exact integral_comp_eval (μ := fun _ : Fin n => μ) (i := l) (f := fun x => φ i x ^ 2) ((m i).pow_const 2).aestronglyMeasurable
    simp only [q, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ii (i : ι) : Integrable (fun z : Fin n → X => (√(n:ℝ))⁻¹ ^ 2 * (∑ l, φ i (z l)) ^ 2) (Measure.pi fun _ : Fin n => μ) := (s2 i).integrable_sq.const_mul _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => ii i, ?_⟩
  rw [integral_finsetSum _ fun i _ => ii i]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [integral_const_mul, v, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc]
  exact mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) inv_mul_le_one

theorem max_abs [Nonempty ι] (x : EuclideanSpace ℝ ι) : |Finset.univ.sup' Finset.univ_nonempty x.ofLp| ≤ ‖x‖ := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x.ofLp
  rw [hj]; exact PiLp.norm_apply_le x j

theorem max_cont [Nonempty ι] : Continuous fun x : EuclideanSpace ℝ ι => Finset.univ.sup' Finset.univ_nonempty x.ofLp :=
  Continuous.finset_sup'_apply _ fun j _ => by fun_prop

/-- **The mean of the largest normalized sum** converges to the mean of the largest coordinate of the Gaussian vector with the same covariances. -/
theorem max_limit [Nonempty ι] (m : ∀ i, Measurable (φ i)) (h2 : ∀ i, MemLp (φ i) 2 μ) (cen : ∀ i, ∫ x, φ i x ∂μ = 0) :
    Tendsto (fun n : ℕ => ∫ z, Finset.univ.sup' Finset.univ_nonempty (heap φ n z).ofLp ∂(Measure.pi fun _ : Fin n => μ)) atTop (𝓝 (∫ x : EuclideanSpace ℝ ι, Finset.univ.sup' Finset.univ_nonempty x.ofLp ∂multivariateGaussian 0 (covs μ φ))) := by
  have sq (x : EuclideanSpace ℝ ι) : (Finset.univ.sup' Finset.univ_nonempty x.ofLp) ^ 2 ≤ ‖x‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (max_abs x) 2
  have i0 : Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖ ^ 2) (multivariateGaussian 0 (covs μ φ)) := (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) (covs μ φ))).integrable_norm_pow two_ne_zero
  have mc : Measurable fun x : EuclideanSpace ℝ ι => (Finset.univ.sup' Finset.univ_nonempty x.ofLp) ^ 2 := max_cont.measurable.pow_const 2
  have j0 : Integrable (fun x : EuclideanSpace ℝ ι => (Finset.univ.sup' Finset.univ_nonempty x.ofLp) ^ 2) (multivariateGaussian 0 (covs μ φ)) :=
    i0.mono' mc.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq x)
  have jn (n : ℕ) : Integrable (fun x : EuclideanSpace ℝ ι => (Finset.univ.sup' Finset.univ_nonempty x.ofLp) ^ 2) ((Measure.pi fun _ : Fin n => μ).map (heap φ n)) := by
    rw [integrable_map_measure mc.aestronglyMeasurable (heap_meas m n).aemeasurable]
    exact (heap_square m h2 cen n).1.mono' (mc.comp (heap_meas m n)).aestronglyMeasurable (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact (abs_of_nonneg (sq_nonneg _)).trans_le (sq _))
  set B := max (∑ i, ∫ x, φ i x ^ 2 ∂μ) (∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂multivariateGaussian 0 (covs μ φ))
  have k := soft_limit (heap_limit m h2 cen) (max_cont (ι := ι)) (B := B) jn (fun n => ?_) j0 ((integral_mono j0 i0 sq).trans (le_max_right _ _))
  · refine k.congr fun n => ?_
    exact integral_map (heap_meas m n).aemeasurable max_cont.measurable.aestronglyMeasurable
  · change ∫ x, _ ∂((Measure.pi fun _ : Fin n => μ).map (heap φ n)) ≤ B
    rw [integral_map (heap_meas m n).aemeasurable mc.aestronglyMeasurable]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (heap_square m h2 cen n).1 (Eventually.of_forall fun z => sq _)).trans ((heap_square m h2 cen n).2.trans (le_max_left _ _))
end GaussianCenters
#print axioms GaussianCenters.max_limit
