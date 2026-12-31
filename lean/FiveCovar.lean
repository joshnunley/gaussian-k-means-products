import FiveReplace
import FiveTag
import FiveCrown
/-! **The covariance of one row at two frames** is `ξ(QᵀV) + tr(L QᵀV)`, where `ξ(R)` is the covariance of the values of
`f` at two standard Gaussian vectors with cross covariance `R`, and `L` is the second moment matrix of the marks. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {f : Ev r → ℝ} {w : Y → Ev r} {C W : ℝ}

/-- The joint law of two standard Gaussian vectors `Y, Y'` with `E Y Y'ᵀ = R`, for any contraction `R`. -/
def coupled (R : Mt r) : Measure (EuclideanSpace ℝ (Fin r ⊕ Fin r)) := multivariateGaussian 0 (fromBlocks 1 R Rᵀ 1)

/-- The first vector of the pair. -/
def left (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : Ev r := toLp 2 fun i => z (Sum.inl i)

/-- The second vector of the pair. -/
def right (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : Ev r := toLp 2 fun i => z (Sum.inr i)

/-- `ξ(R) = cov(f(Y), f(Y'))` for standard Gaussian vectors with `E Y Y'ᵀ = R`. -/
def xi (f : Ev r → ℝ) (R : Mt r) : ℝ := cov[fun z => f (left z), fun z => f (right z); coupled R]

/-- Linear images of a standard Gaussian vector. -/
theorem image_law {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι (Fin d) ℝ) :
    MeasurePreserving (fun x : Fin d → ℝ => (toLp 2 (B *ᵥ x) : EuclideanSpace ℝ ι)) (gauss (Fin d)) (multivariateGaussian 0 (B * Bᵀ)) := by
  have m : Measurable (fun x : Fin d → ℝ => (toLp 2 (B *ᵥ x) : EuclideanSpace ℝ ι)) := (PiLp.continuous_toLp 2 _).measurable.comp B.mulVecLin.continuous_of_finiteDimensional.measurable
  refine ⟨m, ?_⟩
  have : IsProbabilityMeasure ((gauss (Fin d)).map fun x : Fin d → ℝ => (toLp 2 (B *ᵥ x) : EuclideanSpace ℝ ι)) := Measure.isProbabilityMeasure_map m.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have ps : (B * Bᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose B
  rw [charFun_multivariateGaussian ps, charFun_apply, integral_map m.aemeasurable (by fun_prop)]
  have s := charFun_stdGaussian (toLp 2 (Bᵀ *ᵥ t.ofLp) : Ev d)
  rw [← map_pi_eq_stdGaussian, charFun_apply, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable (by fun_prop)] at s
  have e (x : Fin d → ℝ) : ⟪(toLp 2 (B *ᵥ x) : EuclideanSpace ℝ ι), t⟫ = ⟪(toLp 2 x : Ev d), toLp 2 (Bᵀ *ᵥ t.ofLp)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_mulVec, mulVec_transpose]
  simp only [e]
  refine s.trans ?_
  congr 1
  have q : ∑ i, (toLp 2 (Bᵀ *ᵥ t.ofLp) : Ev d) i ^ 2 = t.ofLp ⬝ᵥ (B * Bᵀ) *ᵥ t.ofLp := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
    exact Finset.sum_congr rfl fun i _ => sq _
  have n : ‖(toLp 2 (Bᵀ *ᵥ t.ofLp) : Ev d)‖ ^ 2 = t.ofLp ⬝ᵥ (B * Bᵀ) *ᵥ t.ofLp := (EuclideanSpace.real_norm_sq_eq _).trans q
  rw [← Complex.ofReal_pow, n]
  simp [neg_div]

theorem frame_one (u : St d (Fin r)) : (fr u)ᵀ * fr u = 1 := u.2

/-- The pair of scores of one row. -/
theorem pair_scores (u v : St d (Fin r)) :
    MeasurePreserving (fun x : Fin d → ℝ => (toLp 2 (Sum.elim ((fr u)ᵀ *ᵥ x) ((fr v)ᵀ *ᵥ x)) : EuclideanSpace ℝ (Fin r ⊕ Fin r))) (gauss (Fin d)) (coupled ((fr u)ᵀ * fr v)) := by
  have a := image_law (d := d) (fromRows (fr u)ᵀ (fr v)ᵀ)
  have e : fromRows (fr u)ᵀ (fr v)ᵀ * (fromRows (fr u)ᵀ (fr v)ᵀ)ᵀ = fromBlocks 1 ((fr u)ᵀ * fr v) ((fr u)ᵀ * fr v)ᵀ 1 := by
    rw [transpose_fromRows, fromRows_mul_fromCols]
    simp only [transpose_transpose, transpose_mul, frame_one]
  rw [e] at a
  simp only [fromRows_mulVec] at a
  exact a

theorem side_mean (h : Mild C f) (hd : r ≤ d) (u : St d (Fin r)) : ∫ x : Fin d → ℝ, f (toLp 2 ((fr u)ᵀ *ᵥ x)) ∂gauss (Fin d) = mean f := by
  have m : Measurable fun x : Fin r → ℝ => f (toLp 2 x) := h.meas.comp (PiLp.continuous_toLp 2 _).measurable
  exact (frame_score hd u m).trans (gau_gauss (r := r) m).symm

theorem left_meas : Measurable (left (r := r)) := by unfold left; fun_prop
theorem right_meas : Measurable (right (r := r)) := by unfold right; fun_prop

theorem mild_two (h : Mild C f) (u : St d (Fin r)) : MemLp (fun x : Fin d → ℝ => f (toLp 2 ((fr u)ᵀ *ᵥ x))) 2 (gauss (Fin d)) := by
  have l : Loose C (plain fun x : Fin r → ℝ => f (toLp 2 x)) := ⟨(h.meas.comp (PiLp.continuous_toLp 2 _).measurable).comp measurable_snd, fun _ x => h.le _⟩
  have p : MeasurePreserving (fun x : Fin d → ℝ => ((), x)) (gauss (Fin d)) ((Measure.dirac ()).prod (gauss (Fin d))) := ⟨measurable_const.prodMk measurable_id, by rw [Measure.dirac_prod]⟩
  exact (row_two (ν := Measure.dirac ()) l u).comp_measurePreserving p

/-- The covariance of a centered potential at two frames. -/
theorem plain_cov (h : Mild C f) (m0 : mean f = 0) (hd : r ≤ d) (u v : St d (Fin r)) :
    ∫ x : Fin d → ℝ, f (toLp 2 ((fr u)ᵀ *ᵥ x)) * f (toLp 2 ((fr v)ᵀ *ᵥ x)) ∂gauss (Fin d) = xi f ((fr u)ᵀ * fr v) := by
  have p := pair_scores u v
  have ml : Measurable fun z : EuclideanSpace ℝ (Fin r ⊕ Fin r) => f (left z) := h.meas.comp left_meas
  have mr : Measurable fun z : EuclideanSpace ℝ (Fin r ⊕ Fin r) => f (right z) := h.meas.comp right_meas
  have two (g : EuclideanSpace ℝ (Fin r ⊕ Fin r) → ℝ) (mg : Measurable g) : ∫ z, g z ∂coupled ((fr u)ᵀ * fr v) = ∫ x : Fin d → ℝ, g (toLp 2 (Sum.elim ((fr u)ᵀ *ᵥ x) ((fr v)ᵀ *ᵥ x))) ∂gauss (Fin d) := by
    rw [← p.map_eq, integral_map p.measurable.aemeasurable mg.aestronglyMeasurable]
  have ee : MemLp (fun z => f (left z)) 2 (coupled ((fr u)ᵀ * fr v)) := by
    rw [← p.map_eq]; exact (memLp_map_measure_iff ml.aestronglyMeasurable p.measurable.aemeasurable).mpr (mild_two h u)
  have ff : MemLp (fun z => f (right z)) 2 (coupled ((fr u)ᵀ * fr v)) := by
    rw [← p.map_eq]; exact (memLp_map_measure_iff mr.aestronglyMeasurable p.measurable.aemeasurable).mpr (mild_two h v)
  have : IsProbabilityMeasure (coupled ((fr u)ᵀ * fr v)) := by unfold coupled; infer_instance
  rw [xi, covariance_eq_sub ee ff, two _ ml, two _ mr]
  have a : ∫ x : Fin d → ℝ, f (left (toLp 2 (Sum.elim ((fr u)ᵀ *ᵥ x) ((fr v)ᵀ *ᵥ x)))) ∂gauss (Fin d) = 0 := (side_mean h hd u).trans m0
  rw [a, zero_mul, sub_zero]
  exact (two _ (ml.mul mr)).symm

/-- The second moment matrix of the marks. -/
def marks (ν : Measure Y) (w : Y → Ev r) : Mt r := fun i j => ∫ y, w y i * w y j ∂ν

theorem dot_mild (x : Ev r) (y : Fin r → ℝ) : ⟪x, (toLp 2 y : Ev r)⟫ = x.ofLp ⬝ᵥ y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial]; exact dotProduct_comm _ _

theorem line_cov (x y : Ev r) (u v : St d (Fin r)) :
    ∫ a : Fin d → ℝ, ⟪x, toLp 2 ((fr u)ᵀ *ᵥ a)⟫ * ⟪y, toLp 2 ((fr v)ᵀ *ᵥ a)⟫ ∂gauss (Fin d) = x.ofLp ⬝ᵥ ((fr u)ᵀ * fr v) *ᵥ y.ofLp := by
  have e (z : Ev r) (q : St d (Fin r)) (a : Fin d → ℝ) : ⟪z, toLp 2 ((fr q)ᵀ *ᵥ a)⟫ = ∑ i, (fr q *ᵥ z.ofLp) i * a i := by
    rw [dot_mild, dotProduct_mulVec, vecMul_transpose]; rfl
  simp only [e]
  have i2 (i : Fin d) : MemLp (fun a : Fin d → ℝ => a i) 2 (gauss (Fin d)) := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  have o (i j : Fin d) : ∫ a : Fin d → ℝ, a i * a j ∂gauss (Fin d) = if i = j then 1 else 0 := by
    have p := image_law (d := d) (1 : Matrix (Fin d) (Fin d) ℝ)
    rw [transpose_one, one_mul] at p
    have c := covariance_eval_multivariateGaussian (μ := (0 : Ev d)) (S := (1 : Matrix (Fin d) (Fin d) ℝ)) PosSemidef.one i j
    have ai (i : Fin d) : AEMeasurable (fun x : Ev d => x i) ((gauss (Fin d)).map fun x : Fin d → ℝ => (toLp 2 ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) : Ev d)) := by fun_prop
    rw [← p.map_eq, covariance_map (ai i).aestronglyMeasurable (ai j).aestronglyMeasurable p.measurable.aemeasurable] at c
    simp only [Function.comp_def, one_mulVec] at c
    have m (i : Fin d) : ∫ a : Fin d → ℝ, a i ∂gauss (Fin d) = 0 :=
      (integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x) aestronglyMeasurable_id).trans integral_id_gaussianReal
    rw [covariance_eq_sub (i2 i) (i2 j), m, zero_mul, sub_zero] at c
    exact c.trans (one_apply)
  have q (a : Fin d → ℝ) : (∑ i, (fr u *ᵥ x.ofLp) i * a i) * ∑ i, (fr v *ᵥ y.ofLp) i * a i = ∑ i, ∑ j, (fr u *ᵥ x.ofLp) i * (fr v *ᵥ y.ofLp) j * (a i * a j) := by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have ii (i j : Fin d) : Integrable (fun a : Fin d → ℝ => (fr u *ᵥ x.ofLp) i * (fr v *ᵥ y.ofLp) j * (a i * a j)) (gauss (Fin d)) := ((i2 i).integrable_mul (i2 j)).const_mul _
  simp only [q]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ii i j]
  have s (i : Fin d) : ∫ a : Fin d → ℝ, ∑ j, (fr u *ᵥ x.ofLp) i * (fr v *ᵥ y.ofLp) j * (a i * a j) ∂gauss (Fin d) = (fr u *ᵥ x.ofLp) i * (fr v *ᵥ y.ofLp) i := by
    rw [integral_finsetSum _ fun j _ => ii i j]
    simp only [integral_const_mul, o, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [s]
  change (fr u *ᵥ x.ofLp) ⬝ᵥ (fr v *ᵥ y.ofLp) = _
  rw [← mulVec_mulVec, dotProduct_mulVec _ (fr u)ᵀ, vecMul_transpose]
end GaussianCenters
#print axioms GaussianCenters.line_cov
#print axioms GaussianCenters.plain_cov
