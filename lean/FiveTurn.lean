import FiveJoin
import FiveWave
/-! **Orthogonal maps** act on paths and keep the cost. A function with a symmetry has an agreement with
the same symmetry. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {U : Mt r}

/-- The matrix of a linear isometry. -/
theorem exists_matrix (O : Ev r ≃ₗᵢ[ℝ] Ev r) : ∃ U : Mt r, Uᵀ * U = 1 ∧ (∀ x, act U x = O x) ∧ ∀ x, act Uᵀ x = O.symm x := by
  let T : Ev r →L[ℝ] Ev r := (O : Ev r ≃L[ℝ] Ev r)
  let S : Ev r →L[ℝ] Ev r := (O.symm : Ev r ≃L[ℝ] Ev r)
  let U : Mt r := (toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).symm T
  have hU : act U = T := by simp only [U, act]; exact (toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).apply_symm_apply T
  have hT : ContinuousLinearMap.adjoint T = S := by
    refine (ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_)
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, O y⟫ = ⟪O.symm x, y⟫
    rw [← O.inner_map_map (O.symm x) y, O.apply_symm_apply]
  have hS : act Uᵀ = S := by
    have : Uᵀ = star U := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [← hT, ← hU, this, act, act, map_star, ContinuousLinearMap.star_eq_adjoint]
  refine ⟨U, ?_, fun x => by rw [hU]; rfl, fun x => by rw [hS]; rfl⟩
  apply (toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).injective
  rw [map_mul, map_one]
  change act Uᵀ * act U = 1
  rw [hS, hU]
  ext x : 1
  change O.symm (O x) = x
  exact O.symm_apply_apply x

theorem turn_right (hU : Uᵀ * U = 1) : U * Uᵀ = 1 := mul_eq_one_comm.mp hU

theorem turn_one (hU : Uᵀ * U = 1) : U * 1 * Uᵀ = 1 := by rw [Matrix.mul_one, turn_right hU]

theorem turn_psd {R : Mt r} (h : R.PosSemidef) : (U * R * Uᵀ).PosSemidef := by
  have := h.mul_mul_conjTranspose_same U
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem turn_pd (hU : Uᵀ * U = 1) {R : Mt r} (h : R.PosDef) : (U * R * Uᵀ).PosDef := by
  have := h.mul_mul_conjTranspose_same (B := U) (by
    intro x y e
    have := congrArg (fun z => z ᵥ* Uᵀ) e
    simpa [vecMul_vecMul, turn_right hU] using this)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

theorem turn_nonneg {R : Mt r} (h : 0 ≤ R) : 0 ≤ U * R * Uᵀ := nonneg_iff_posSemidef.mpr (turn_psd (nonneg_iff_posSemidef.mp h))

theorem turn_sub (A B : Mt r) : U * (A - B) * Uᵀ = U * A * Uᵀ - U * B * Uᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]

theorem quad_turn (v : Ev r) (R : Mt r) : quad v (U * R * Uᵀ) = quad (act Uᵀ v) R := by
  have e : (act Uᵀ v).ofLp = Uᵀ *ᵥ v.ofLp := rfl
  rw [quad, quad, e, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem gau_turn {R : Mt r} (hR : R.PosSemidef) : (gau R).map (act U) = gau (U * R * Uᵀ) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (act U).continuous.measurable.aemeasurable (by fun_prop)]
  have e (x : Ev r) : ⟪act U x, t⟫ = ⟪x, act Uᵀ t⟫ := by
    have : Uᵀ = star U := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [this, act, act, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp_rw [e]
  have q := quad_turn (U := U) t R
  unfold quad at q
  rw [← charFun_apply, charFun_multivariateGaussian hR, charFun_multivariateGaussian (turn_psd hR), q]
  simp

/-- The agreement under a turn. -/
theorem agree_turn (hU : Uᵀ * U = 1) {δ : ℝ} {f : Ev r → ℝ} (h : Within δ f) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    agree f (U * R * Uᵀ) = agree (fun x => f (act U x)) R := by
  have mU : Measurable (act U) := (act U).continuous.measurable
  have hR := nonneg_iff_posSemidef.mp h0
  have hS := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
  have e : 1 - U * R * Uᵀ = U * (1 - R) * Uᵀ := by rw [turn_sub, turn_one hU]
  have i (x : Ev r) : ∫ g', f (x + g') ∂gau (1 - U * R * Uᵀ) = ∫ g', f (x + act U g') ∂gau (1 - R) := by
    rw [e, ← gau_turn hS, integral_map mU.aemeasurable (h.shift x).meas.aestronglyMeasurable]
  rw [agree, ← gau_turn hR, integral_map mU.aemeasurable (h.avg _).sq.meas.aestronglyMeasurable, agree]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [i, map_add]

/-! ### Turned paths -/
section path
variable (hU : Uᵀ * U = 1) (p : Path r)

/-- The turned path. -/
def turned : Path r where
  l := p.l
  s := p.s
  q j := U * p.q j * Uᵀ
  start := p.start
  increasing := p.increasing
  below := p.below
  psd := turn_psd p.psd
  mono j := by rw [← turn_sub]; exact turn_psd (p.mono j)
  last := by rw [← turn_one hU, ← turn_sub]; exact turn_pd hU p.last

theorem turned_jump (j : ℕ) : (turned hU p).jump j = U * p.jump j * Uᵀ := by
  rw [Path.jump, Path.jump]
  by_cases h : j < p.l + 1
  · rw [dif_pos h, dif_pos (show j < (turned hU p).l + 1 from h), inc_diff, inc_diff]
    refine Fin.cases ?_ (fun i => ?_) (⟨j, h⟩ : Fin (p.l + 1))
    · change U * p.q 0 * Uᵀ - 0 = U * (p.q 0 - 0) * Uᵀ; simp
    · change U * p.q i.succ * Uᵀ - U * p.q i.castSucc * Uᵀ = U * (p.q i.succ - p.q i.castSucc) * Uᵀ; rw [turn_sub]
  · rw [dif_neg h, dif_neg (show ¬ j < (turned hU p).l + 1 from h)]; simp

theorem turned_D (j : ℕ) : D (turned hU p) j = U * D p j * Uᵀ := by
  rw [D, D, turn_sub, turn_one hU, Path.E, Path.E, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [turned_jump, Matrix.mul_smul, Matrix.smul_mul]; rfl

include hU in
theorem turned_det (R : Mt r) : (U * R * Uᵀ).det = R.det := by
  have : U.det * U.det = 1 := by have := congrArg Matrix.det hU; rwa [det_mul, det_transpose, det_one] at this
  rw [det_mul, det_mul, det_transpose]
  linear_combination R.det * this

theorem turned_A : (turned hU p).A = p.A := by
  have a := A_sum (turned hU p)
  have b := A_sum p
  have l (j : ℕ) : ld (turned hU p) j = ld p j := by rw [ld, ld, turned_D, turned_det hU]
  have t : ((D (turned hU p) 0)⁻¹ * (turned hU p).q 0).trace = ((D p 0)⁻¹ * p.q 0).trace := by
    have i : (U * D p 0 * Uᵀ)⁻¹ = U * (D p 0)⁻¹ * Uᵀ := by
      refine inv_eq_right_inv ?_
      have d : D p 0 * (D p 0)⁻¹ = 1 := mul_nonsing_inv _ (D_pos p (Nat.zero_le _)).det_pos.ne'.isUnit
      calc U * D p 0 * Uᵀ * (U * (D p 0)⁻¹ * Uᵀ) = U * D p 0 * (Uᵀ * U) * (D p 0)⁻¹ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hU, Matrix.mul_one, Matrix.mul_assoc U, d, Matrix.mul_one, turn_right hU]
    rw [turned_D, i]
    change (U * (D p 0)⁻¹ * Uᵀ * (U * p.q 0 * Uᵀ)).trace = _
    have : U * (D p 0)⁻¹ * Uᵀ * (U * p.q 0 * Uᵀ) = U * ((D p 0)⁻¹ * p.q 0 * Uᵀ) := by
      calc _ = U * (D p 0)⁻¹ * (Uᵀ * U) * p.q 0 * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, trace_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]
  simp only [l, t] at a
  have : 2 * (turned hU p).A = 2 * p.A := by rw [a, b]; rfl
  linarith

theorem turned_gain (c : Mt r → ℝ) : gain c (turned hU p) = gain (fun R => c (U * R * Uᵀ)) p := by
  rw [gain_sum, gain_sum]
  simp only [Matrix.mul_zero, Matrix.zero_mul, turn_one hU]
  rfl
end path

/-- The gain only depends on the values between zero and the identity. -/
theorem gain_congr {c c' : Mt r → ℝ} (h : ∀ R, 0 ≤ R → R ≤ 1 → c R = c' R) (p : Path r) : gain c p = gain c' p := by
  rw [gain_eq, gain_eq, h 1 zero_le_one le_rfl]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => h _ (Projection.Gibbs.at_pos p t) (Projection.Gibbs.at_cap p t)
end GaussianCenters
#print axioms GaussianCenters.turned_A
#print axioms GaussianCenters.agree_turn
