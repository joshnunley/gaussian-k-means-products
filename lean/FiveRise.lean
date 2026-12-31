import FiveModulus
import FiveSubg
import FiveLoose
import PursuitGaussJensen
import PursuitFrameBall
import AccessTail
/-! **Increments of sums over rows.** A centered change of a row value which is bounded by the change
of a few Gaussian linear forms is sub-Gaussian, with the square of the distance as its scale. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {d m : ℕ}

/-- The space of parameters. -/
abbrev Pr (d m : ℕ) := EuclideanSpace ℝ (Fin d × Fin m)

/-- A parameter as a matrix. -/
def mat (a : Pr d m) : Matrix (Fin d) (Fin m) ℝ := fun i j => a (i, j)

theorem mat_sub (a b : Pr d m) : mat (a - b) = mat a - mat b := rfl

/-- The linear forms of a parameter at a row. -/
def cross (a : Pr d m) (x : Fin d → ℝ) : Ev m := toLp 2 ((mat a)ᵀ *ᵥ x)

theorem cross_apply (a : Pr d m) (x : Fin d → ℝ) (j : Fin m) : cross a x j = (fun i => a (i, j)) ⬝ᵥ x := rfl

theorem cross_cont (a : Pr d m) : Continuous (cross a) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  change Continuous fun x : Fin d → ℝ => ∑ i, a (i, j) * x i
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem line_law (a : Fin d → ℝ) : (gauss (Fin d)).map (fun x => a ⬝ᵥ x) = gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  have h := map_dual_stdGaussian (E := EuclideanSpace ℝ (Fin d)) (innerSL ℝ (toLp 2 a))
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable] at h
  have e1 : (⇑(innerSL ℝ (toLp 2 a : EuclideanSpace ℝ (Fin d))) ∘ toLp 2) = fun x : Fin d → ℝ => a ⬝ᵥ x := by
    funext x
    simp only [Function.comp_apply, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have e2 : ‖innerSL ℝ (toLp 2 a : EuclideanSpace ℝ (Fin d))‖ ^ 2 = a ⬝ᵥ a := by
    rw [innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [e1, e2] at h
  exact h

theorem root_exp {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) : √(1 / (1 - 2 * s)) ≤ Real.exp (2 * s) := by
  rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have p : 0 < 1 - 2 * s := by linarith
  have a := Real.add_one_le_exp (4 * s)
  have e : ((2:ℕ):ℝ) * (2 * s) = 4 * s := by push_cast; ring
  rw [e]
  refine le_trans ?_ a
  rw [div_le_iff₀ p]
  nlinarith

/-- The exponential square of one normalized linear form. -/
theorem line_exp {a : Fin d → ℝ} (ha : 0 < a ⬝ᵥ a) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    Integrable (fun x : Fin d → ℝ => Real.exp (s * ((a ⬝ᵥ x) ^ 2 / (a ⬝ᵥ a)))) (gauss (Fin d)) ∧ ∫ x : Fin d → ℝ, Real.exp (s * ((a ⬝ᵥ x) ^ 2 / (a ⬝ᵥ a))) ∂gauss (Fin d) ≤ Real.exp (2 * s) := by
  set v := a ⬝ᵥ a with hv
  have sv : 0 < √v := Real.sqrt_pos.mpr ha
  have sq : √v ^ 2 = v := Real.sq_sqrt ha.le
  have l : (gauss (Fin d)).map (fun x => ((√v)⁻¹ • a) ⬝ᵥ x) = gaussianReal 0 1 := by
    rw [line_law, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← hv]
    have : (√v)⁻¹ * (√v)⁻¹ * v = 1 := by rw [← mul_inv, ← pow_two, sq]; exact inv_mul_cancel₀ ha.ne'
    rw [this, Real.toNNReal_one]
  have mm : Measurable fun x : Fin d → ℝ => ((√v)⁻¹ • a) ⬝ᵥ x := by
    unfold dotProduct; exact Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have e (x : Fin d → ℝ) : Real.exp (s * ((a ⬝ᵥ x) ^ 2 / v)) = (fun y : ℝ => Real.exp (s * y ^ 2)) (((√v)⁻¹ • a) ⬝ᵥ x) := by
    simp only
    rw [smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, sq]; congr 2; ring
  have mg : Measurable fun y : ℝ => Real.exp (s * y ^ 2) := by fun_prop
  have val := Access.Exposure.integral_exp_sq (t := s) (by linarith)
  have ig : Integrable (fun y : ℝ => Real.exp (s * y ^ 2)) (gaussianReal 0 1) := by
    by_contra no
    rw [integral_undef no] at val
    have : 0 < √(1 / (1 - 2 * s)) := Real.sqrt_pos.mpr (by have : 0 < 1 - 2 * s := by linarith
                                                           positivity)
    linarith
  simp only [e]
  constructor
  · rw [← l] at ig
    exact (integrable_map_measure mg.aestronglyMeasurable mm.aemeasurable).mp ig
  · have := integral_map (μ := gauss (Fin d)) mm.aemeasurable (f := fun y : ℝ => Real.exp (s * y ^ 2)) mg.aestronglyMeasurable
    rw [l] at this
    rw [← this, val]
    exact root_exp h0 h1

theorem par_norm (a : Pr d m) : ‖a‖ ^ 2 = ∑ j, (fun i => a (i, j)) ⬝ᵥ (fun i => a (i, j)) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [dotProduct, sq]

/-- The exponential square of the linear forms. -/
theorem cross_exp {a : Pr d m} (ha : 0 < ‖a‖) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    Integrable (fun x : Fin d → ℝ => Real.exp (s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2))) (gauss (Fin d)) ∧ ∫ x : Fin d → ℝ, Real.exp (s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2)) ∂gauss (Fin d) ≤ Real.exp (2 * s) := by
  classical
  let c (j : Fin m) : Fin d → ℝ := fun i => a (i, j)
  let v (j : Fin m) : ℝ := c j ⬝ᵥ c j
  have v0 (j) : 0 ≤ v j := by simp only [v, dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs : ∑ j, v j / ‖a‖ ^ 2 = 1 := by rw [← Finset.sum_div, ← par_norm]; exact div_self (by positivity)
  -- one form at a time
  let q (j : Fin m) (x : Fin d → ℝ) : ℝ := s * ((c j ⬝ᵥ x) ^ 2 / v j)
  have one (j) : Integrable (fun x => Real.exp (q j x)) (gauss (Fin d)) ∧ ∫ x, Real.exp (q j x) ∂gauss (Fin d) ≤ Real.exp (2 * s) := by
    rcases (v0 j).eq_or_lt with h | h
    · have e : (fun x => Real.exp (q j x)) = fun _ => 1 := by funext x; simp only [q, ← h, div_zero, mul_zero, Real.exp_zero]
      rw [e]
      refine ⟨integrable_const _, ?_⟩
      simp only [integral_const, probReal_univ, one_smul]
      exact Real.one_le_exp (by linarith)
    · exact line_exp h h0 h1
  have pt (x : Fin d → ℝ) : Real.exp (s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2)) ≤ ∑ j, v j / ‖a‖ ^ 2 * Real.exp (q j x) := by
    have e : s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2) = ∑ j, (v j / ‖a‖ ^ 2) • q j x := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [cross_apply, smul_eq_mul]
      change s * ((c j ⬝ᵥ x) ^ 2 / ‖a‖ ^ 2) = v j / ‖a‖ ^ 2 * (s * ((c j ⬝ᵥ x) ^ 2 / v j))
      rcases (v0 j).eq_or_lt with h | h
      · have : c j = 0 := dotProduct_self_eq_zero.mp h.symm
        rw [this]; simp
      · field_simp
    rw [e]
    have := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun j => v j / ‖a‖ ^ 2) (p := fun j => q j x) (fun j _ => div_nonneg (v0 j) (by positivity)) hs fun _ _ => mem_univ _
    simpa only [smul_eq_mul] using this
  have is : Integrable (fun x => ∑ j, v j / ‖a‖ ^ 2 * Real.exp (q j x)) (gauss (Fin d)) := integrable_finsetSum _ fun j _ => (one j).1.const_mul _
  have mc : Measurable fun x : Fin d → ℝ => Real.exp (s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2)) := by
    have := (cross_cont a).norm.measurable
    fun_prop
  have i1 : Integrable (fun x : Fin d → ℝ => Real.exp (s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2))) (gauss (Fin d)) :=
    is.mono' mc.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, Real.abs_exp]; exact pt x)
  refine ⟨i1, (integral_mono i1 is pt).trans ?_⟩
  rw [integral_finsetSum _ fun j _ => (one j).1.const_mul _]
  simp only [integral_const_mul]
  refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (one j).2 (div_nonneg (v0 j) (by positivity))).trans_eq ?_
  rw [← Finset.sum_mul, hs, one_mul]

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- The normalized size of the change of a row. -/
def rush (a : Pr d m) (p : Y × (Fin d → ℝ)) : ℝ := (‖cross a p.2‖ / ‖a‖ + 1) ^ 2

theorem rush_heavy {a : Pr d m} (ha : 0 < ‖a‖) : Heavy (rush (Y := Y) a) (ν.prod (gauss (Fin d))) := by
  have mc : Measurable fun x : Fin d → ℝ => ‖cross a x‖ := (cross_cont a).norm.measurable
  have mw : Measurable (rush (Y := Y) a) := (((mc.div_const _).add_const _).pow_const 2).comp measurable_snd
  have dom (s : ℝ) (h0 : 0 ≤ s) (p : Y × (Fin d → ℝ)) : Real.exp (s * rush a p) ≤ Real.exp (2 * s) * Real.exp (2 * s * (‖cross a p.2‖ ^ 2 / ‖a‖ ^ 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : rush a p ≤ 2 + 2 * (‖cross a p.2‖ ^ 2 / ‖a‖ ^ 2) := by
      rw [rush, ← div_pow]; nlinarith [sq_nonneg (‖cross a p.2‖ / ‖a‖ - 1)]
    calc _ ≤ s * (2 + 2 * (‖cross a p.2‖ ^ 2 / ‖a‖ ^ 2)) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have key (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 8) := cross_exp ha (s := 2 * s) (by linarith) (by linarith)
  have i (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 8) : Integrable (fun p : Y × (Fin d → ℝ) => Real.exp (s * rush a p)) (ν.prod (gauss (Fin d))) :=
    (((key s h0 h1).1.const_mul (Real.exp (2 * s))).comp_snd ν).mono' (mw.const_mul s).exp.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, Real.abs_exp]; exact dom s h0 p)
  refine ⟨mw, fun p => sq_nonneg _, i, fun s h0 h1 => ?_⟩
  have m := integral_mono (i s h0 h1) (((key s h0 h1).1.const_mul (Real.exp (2 * s))).comp_snd ν) (dom s h0)
  rw [integral_fun_snd (μ := ν) (ν := gauss (Fin d)) (fun x : Fin d → ℝ => Real.exp (2 * s) * Real.exp (2 * s * (‖cross a x‖ ^ 2 / ‖a‖ ^ 2)))] at m
  simp only [probReal_univ, one_smul] at m
  rw [integral_const_mul] at m
  refine m.trans ((mul_le_mul_of_nonneg_left (key s h0 h1).2 (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
end GaussianCenters
#print axioms GaussianCenters.rush_heavy
