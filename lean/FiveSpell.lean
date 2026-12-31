import FiveModel
/-! **The curve in the formula for the limit** is the covariance of the maximum at two standard Gaussian vectors with correlation `s I`:
`χ(s) = ξ(s I)` for `0 ≤ s ≤ 1`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {f : Ev r → ℝ} {C s : ℝ}

/-- Two standard vectors with correlation `s`. -/
def twain (s : ℝ) (p : (Fin r → ℝ) × (Fin r → ℝ)) : EuclideanSpace ℝ (Fin r ⊕ Fin r) := toLp 2 (Sum.elim p.1 fun i => s * p.1 i + √(1 - s ^ 2) * p.2 i)

theorem gauss_char (t : Fin r → ℝ) : ∫ x : Fin r → ℝ, Complex.exp ((∑ i, x i * t i : ℝ) * Complex.I) ∂gauss (Fin r) = Complex.exp (-((∑ i, t i ^ 2 : ℝ) : ℂ) / 2) := by
  have a := charFun_stdGaussian (toLp 2 t : Ev r)
  rw [← map_pi_eq_stdGaussian, charFun_apply, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable (by fun_prop)] at a
  have q (x : Fin r → ℝ) : ⟪(toLp 2 x : Ev r), toLp 2 t⟫ = ∑ i, x i * t i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [q] at a
  refine a.trans ?_
  rw [← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]

theorem twain_law (h0 : 0 ≤ s) (h1 : s ≤ 1) : MeasurePreserving (twain (r := r) s) ((gauss (Fin r)).prod (gauss (Fin r))) (coupled (s • 1)) := by
  have m : Measurable (twain (r := r) s) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i => ?_)
    rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have s2 : 0 ≤ 1 - s ^ 2 := by nlinarith
  have quad (t : Fin r ⊕ Fin r → ℝ) : t ⬝ᵥ (fromBlocks 1 (s • 1) (s • 1 : Mt r)ᵀ 1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ) *ᵥ t
      = ∑ i, (t (Sum.inl i) + s * t (Sum.inr i)) ^ 2 + ∑ i, (√(1 - s ^ 2) * t (Sum.inr i)) ^ 2 := by
    rw [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transpose_smul, transpose_one, smul_mulVec, one_mulVec, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rw [mul_pow, Real.sq_sqrt s2]; ring
  have ps : (fromBlocks 1 (s • 1) (s • 1 : Mt r)ᵀ 1 : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
    · rw [IsHermitian, fromBlocks_conjTranspose]; simp
    · rw [star_trivial, quad]; positivity
  refine ⟨m, ?_⟩
  have : IsProbabilityMeasure (((gauss (Fin r)).prod (gauss (Fin r))).map (twain (r := r) s)) := Measure.isProbabilityMeasure_map m.aemeasurable
  have : IsProbabilityMeasure (coupled (s • 1 : Mt r)) := by unfold coupled; infer_instance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [coupled, charFun_multivariateGaussian ps, quad, charFun_apply, integral_map m.aemeasurable (by fun_prop)]
  have q (p : (Fin r → ℝ) × (Fin r → ℝ)) : Complex.exp (⟪twain s p, t⟫ * Complex.I)
      = Complex.exp ((∑ i, p.1 i * (t (Sum.inl i) + s * t (Sum.inr i)) : ℝ) * Complex.I) * Complex.exp ((∑ i, p.2 i * (√(1 - s ^ 2) * t (Sum.inr i)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, PiLp.inner_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 4
    funext i
    simp only [twain, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]; ring
  simp only [q]
  rw [integral_prod_mul (μ := gauss (Fin r)) (ν := gauss (Fin r)) (fun x : Fin r → ℝ => Complex.exp ((∑ i, x i * (t (Sum.inl i) + s * t (Sum.inr i)) : ℝ) * Complex.I))
    (fun z : Fin r → ℝ => Complex.exp ((∑ i, z i * (√(1 - s ^ 2) * t (Sum.inr i)) : ℝ) * Complex.I)), gauss_char, gauss_char, ← Complex.exp_add]
  congr 1
  push_cast
  simp; ring

/-- The covariance at a multiple of the identity. -/
theorem xi_agree (h : Mild C f) (m0 : mean f = 0) (h0 : 0 ≤ s) (h1 : s ≤ 1) : xi f (s • 1) = agree f (s • 1) := by
  have p := twain_law (r := r) h0 h1
  have : IsProbabilityMeasure (coupled (s • 1 : Mt r)) := by unfold coupled; infer_instance
  have ml : Measurable fun z : EuclideanSpace ℝ (Fin r ⊕ Fin r) => f (left z) := h.meas.comp left_meas
  have mr : Measurable fun z : EuclideanSpace ℝ (Fin r ⊕ Fin r) => f (right z) := h.meas.comp right_meas
  have C0 : 0 ≤ C := h.pos
  have two : MemLp (fun z : EuclideanSpace ℝ (Fin r ⊕ Fin r) => C * (1 + ‖z‖)) 2 (coupled (s • 1)) :=
    ((memLp_const (1:ℝ)).add (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin r ⊕ Fin r)) (fromBlocks 1 (s • 1) (s • 1 : Mt r)ᵀ 1))).norm).const_mul C
  have l (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : ‖left z‖ ≤ ‖z‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have q (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : ‖right z‖ ≤ ‖z‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ll : MemLp (fun z => f (left z)) 2 (coupled (s • 1)) := two.mono' ml.aestronglyMeasurable (Eventually.of_forall fun z => (h.le _).trans (mul_le_mul_of_nonneg_left (by linarith [l z]) C0))
  have rr : MemLp (fun z => f (right z)) 2 (coupled (s • 1)) := two.mono' mr.aestronglyMeasurable (Eventually.of_forall fun z => (h.le _).trans (mul_le_mul_of_nonneg_left (by linarith [q z]) C0))
  have tr (g : EuclideanSpace ℝ (Fin r ⊕ Fin r) → ℝ) (mg : Measurable g) : ∫ z, g z ∂coupled (s • 1) = ∫ p, g (twain s p) ∂(gauss (Fin r)).prod (gauss (Fin r)) := by
    rw [← p.map_eq, integral_map p.measurable.aemeasurable mg.aestronglyMeasurable]
  have a : ∫ z, f (left z) ∂coupled (s • 1) = 0 := by
    rw [tr _ ml]
    have b := integral_fun_fst (μ := gauss (Fin r)) (ν := gauss (Fin r)) fun x : Fin r → ℝ => f (toLp 2 x)
    rw [probReal_univ, one_smul] at b
    exact b.trans ((gau_gauss (r := r) (h.meas.comp (PiLp.continuous_toLp 2 _).measurable)).symm.trans m0)
  have i : Integrable (fun p : (Fin r → ℝ) × (Fin r → ℝ) => f (left (twain s p)) * f (right (twain s p))) ((gauss (Fin r)).prod (gauss (Fin r))) := by
    have := ll.integrable_mul rr
    rw [← p.map_eq] at this
    exact this.comp_measurable p.measurable
  rw [xi, covariance_eq_sub ll rr, a, zero_mul, sub_zero, agree_corr h h0 h1]
  refine (tr _ (ml.mul mr)).trans ((integral_prod _ i).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact integral_const_mul (f (toLp 2 x)) fun z : Fin r → ℝ => f (toLp 2 fun i => s * x i + √(1 - s ^ 2) * z i)

/-- **The curve of the formula for the limit** is `χ(s) = ξ(s I)`. -/
theorem chi_xi (h : Simplex r e) (hs : s ∈ Icc (0:ℝ) 1) : xi (top e) (s • 1) = ser (chi e) s := by
  rw [← xi_crest h, xi_agree (crest_lip h).mild (crest_mean h) hs.1 hs.2, chi_ser h hs]
end GaussianCenters
#print axioms GaussianCenters.chi_xi
