import FiveCovar
/-! **The marked Gaussian field**: the field with covariance `ξ(QᵀV)` plus an independent linear field `⟨G L^{1/2}, Q⟩`
has the covariance of one marked row. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {f : Ev r → ℝ} {w : Y → Ev r} {C W : ℝ}

theorem marks_quad (h : Tags ν w W) (R : Mt r) : ∫ y, (w y).ofLp ⬝ᵥ R *ᵥ (w y).ofLp ∂ν = trace (marks ν w * R) := by
  have c (i : Fin r) : MemLp (fun y => w y i) 2 ν := by
    refine (memLp_const W).mono' ((measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp h.meas)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    exact (PiLp.norm_apply_le (w y) i).trans (h.le y)
  have ii (i j : Fin r) : Integrable (fun y => w y i * w y j) ν := (c i).integrable_mul (c j)
  have e (y : Y) : (w y).ofLp ⬝ᵥ R *ᵥ (w y).ofLp = ∑ i, ∑ j, R i j * (w y i * w y j) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  have t : trace (marks ν w * R) = ∑ i, ∑ j, R i j * marks ν w i j := by
    rw [trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : marks ν w j i = marks ν w i j := by simp only [marks, mul_comm]
    rw [this, mul_comm]
  have ig (i j : Fin r) : Integrable (fun y => R i j * (w y i * w y j)) ν := (ii i j).const_mul _
  rw [t, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ig i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ig i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **The covariance of a marked row at two frames.** -/
theorem tag_cov (h : Mild C f) (m0 : mean f = 0) (t : Tags ν w W) (hd : r ≤ d) (u v : St d (Fin r)) :
    rowcov (tag f w) ν u v = xi f ((fr u)ᵀ * fr v) + trace (marks ν w * ((fr u)ᵀ * fr v)) := by
  have : Nonempty Y := ν.nonempty_of_neZero
  let A (u : St d (Fin r)) (p : Y × (Fin d → ℝ)) : ℝ := f (toLp 2 ((fr u)ᵀ *ᵥ p.2))
  let B (u : St d (Fin r)) (p : Y × (Fin d → ℝ)) : ℝ := ⟪w p.1, toLp 2 ((fr u)ᵀ *ᵥ p.2)⟫
  have a2 (u : St d (Fin r)) : MemLp (A u) 2 (ν.prod (gauss (Fin d))) := (mild_two h u).comp_measurePreserving measurePreserving_snd
  have z : Mild 0 (fun _ : Ev r => (0:ℝ)) := ⟨measurable_const, fun _ => by simp⟩
  have b2 (u : St d (Fin r)) : MemLp (B u) 2 (ν.prod (gauss (Fin d))) := by
    refine (row_two (tag_loose z t) u).congr_norm ?_ (Eventually.of_forall fun p => ?_)
    · refine (row_meas (tag_loose z t) u).aestronglyMeasurable.congr (Eventually.of_forall fun p => ?_)
      change (0:ℝ) + _ = _; rw [zero_add]
    · change ‖(0:ℝ) + _‖ = _; rw [zero_add]
  have iaa : Integrable (fun p => A u p * A v p) (ν.prod (gauss (Fin d))) := (a2 u).integrable_mul (a2 v)
  have iab (u v : St d (Fin r)) : Integrable (fun p => A u p * B v p) (ν.prod (gauss (Fin d))) := (a2 u).integrable_mul (b2 v)
  have iba : Integrable (fun p => B u p * A v p) (ν.prod (gauss (Fin d))) := (b2 u).integrable_mul (a2 v)
  have ibb : Integrable (fun p => B u p * B v p) (ν.prod (gauss (Fin d))) := (b2 u).integrable_mul (b2 v)
  have e (p : Y × (Fin d → ℝ)) : rowval (tag f w) p u * rowval (tag f w) p v = A u p * A v p + (A u p * B v p + (B u p * A v p + B u p * B v p)) := by
    change (A u p + B u p) * (A v p + B v p) = _; ring
  have cross (u v : St d (Fin r)) : ∫ p, A u p * B v p ∂ν.prod (gauss (Fin d)) = 0 := by
    rw [integral_prod_symm _ (iab u v)]
    refine (integral_congr_ae (g := fun _ => (0:ℝ)) (Eventually.of_forall fun x => ?_)).trans (integral_zero _ _)
    change ∫ y, f (toLp 2 ((fr u)ᵀ *ᵥ x)) * ⟪w y, toLp 2 ((fr v)ᵀ *ᵥ x)⟫ ∂ν = 0
    rw [integral_const_mul]
    have i := integral_inner (𝕜 := ℝ) t.int (toLp 2 ((fr v)ᵀ *ᵥ x) : Ev r)
    rw [t.cen, inner_zero_right] at i
    have j : ∫ y, ⟪w y, toLp 2 ((fr v)ᵀ *ᵥ x)⟫ ∂ν = 0 := (integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)).trans i
    rw [j, mul_zero]
  have aa : ∫ p, A u p * A v p ∂ν.prod (gauss (Fin d)) = xi f ((fr u)ᵀ * fr v) := by
    rw [integral_prod _ iaa]
    refine (integral_congr_ae (g := fun _ => xi f ((fr u)ᵀ * fr v)) (Eventually.of_forall fun y => plain_cov h m0 hd u v)).trans ?_
    simp
  have bb : ∫ p, B u p * B v p ∂ν.prod (gauss (Fin d)) = trace (marks ν w * ((fr u)ᵀ * fr v)) := by
    rw [integral_prod _ ibb, ← marks_quad t]
    exact integral_congr_ae (Eventually.of_forall fun y => line_cov (w y) (w y) u v)
  have ba : ∫ p, B u p * A v p ∂ν.prod (gauss (Fin d)) = 0 := by
    simp only [mul_comm (B u _)]; exact cross v u
  rw [rowcov]
  simp only [e]
  have s1 : Integrable (fun p => B u p * A v p + B u p * B v p) (ν.prod (gauss (Fin d))) := iba.add ibb
  have s2 : Integrable (fun p => A u p * B v p + (B u p * A v p + B u p * B v p)) (ν.prod (gauss (Fin d))) := (iab u v).add s1
  rw [integral_add iaa s2, integral_add (iab u v) s1, integral_add iba ibb, aa, cross, ba, bb]
  ring
/-- The linear field `⟨G S, Q⟩`. -/
def linfield (S : Mt r) (u : St d (Fin r)) (G : Fin d → Fin r → ℝ) : ℝ := ∑ i, ∑ j, (Matrix.of G * S) i j * fr u i j

theorem linfield_eq (S : Mt r) (u : St d (Fin r)) (G : Fin d → Fin r → ℝ) : linfield S u G = ∑ i, ∑ l, G i l * (fr u * Sᵀ) i l := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum, of_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring

theorem linfield_cont (S : Mt r) (G : Fin d → Fin r → ℝ) : Continuous fun u : St d (Fin r) => linfield S u G :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp fr_cont))

/-- The values of the linear field at finitely many frames as a linear map of the coefficients. -/
def linmap {ι : Type*} (S : Mt r) (x : ι → St d (Fin r)) : (Fin d → Fin r → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun G k := linfield S (x k) G
  map_add' G G' := by
    funext k
    simp only [linfield_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c G := by
    funext k
    simp only [linfield_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

theorem coord_two (i : Fin d) (l : Fin r) : MemLp (fun G : Fin d → Fin r → ℝ => G i l) 2 (Measure.pi fun _ : Fin d => gauss (Fin r)) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) l)).comp_measurePreserving (measurePreserving_eval (fun _ : Fin d => gauss (Fin r)) i)

theorem coord_mean (i : Fin d) (l : Fin r) : ∫ G : Fin d → Fin r → ℝ, G i l ∂(Measure.pi fun _ : Fin d => gauss (Fin r)) = 0 := by
  have a := integral_comp_eval (μ := fun _ : Fin d => gauss (Fin r)) (i := i) (f := fun x : Fin r → ℝ => x l) (measurable_pi_apply l).aestronglyMeasurable
  have b := integral_comp_eval (μ := fun _ : Fin r => gaussianReal 0 1) (i := l) (f := fun x : ℝ => x) aestronglyMeasurable_id
  exact a.trans (b.trans integral_id_gaussianReal)

theorem coord_cov (i i' : Fin d) (l l' : Fin r) : ∫ G : Fin d → Fin r → ℝ, G i l * G i' l' ∂(Measure.pi fun _ : Fin d => gauss (Fin r)) = if i = i' ∧ l = l' then 1 else 0 := by
  by_cases hi : i = i'
  · subst hi
    have a := integral_comp_eval (μ := fun _ : Fin d => gauss (Fin r)) (i := i) (f := fun x : Fin r → ℝ => x l * x l') (by fun_prop)
    refine a.trans ?_
    by_cases hl : l = l'
    · subst hl
      rw [if_pos ⟨rfl, rfl⟩]
      have b := integral_comp_eval (μ := fun _ : Fin r => gaussianReal 0 1) (i := l) (f := fun x : ℝ => x * x) (by fun_prop)
      refine b.trans ?_
      have v := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at v
      simpa [sq] using v
    · rw [if_neg fun h => hl h.2]
      have ind := (iIndepFun_pi (μ := fun _ : Fin r => gaussianReal 0 1) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hl
      have m := ind.integral_fun_mul_eq_mul_integral (measurable_pi_apply l).aestronglyMeasurable (measurable_pi_apply l').aestronglyMeasurable
      refine m.trans ?_
      have b := integral_comp_eval (μ := fun _ : Fin r => gaussianReal 0 1) (i := l) (f := fun x : ℝ => x) aestronglyMeasurable_id
      rw [b, integral_id_gaussianReal, zero_mul]
  · rw [if_neg fun h => hi h.1]
    have ind := (iIndepFun_pi (μ := fun _ : Fin d => gauss (Fin r)) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hi
    have ind' := ind.comp (measurable_pi_apply l) (measurable_pi_apply l')
    have m := ind'.integral_fun_mul_eq_mul_integral (coord_two i l).aestronglyMeasurable (coord_two i' l').aestronglyMeasurable
    refine m.trans ?_
    simp only [Function.comp_apply, coord_mean, zero_mul]

/-- Products of Gaussian measures are Gaussian. -/
theorem pi_gaussian {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    (μ : ∀ i, Measure (E i)) [∀ i, IsGaussian (μ i)] : IsGaussian (Measure.pi μ) := by
  have ind := iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id
  have a := ind.hasGaussianLaw fun i => (⟨by
    have := (measurePreserving_eval μ i).map_eq
    change IsGaussian ((Measure.pi μ).map (Function.eval i))
    rw [this]; infer_instance⟩ : HasGaussianLaw (fun x : ∀ i, E i => x i) (Measure.pi μ))
  have b := a.isGaussian_map
  change IsGaussian ((Measure.pi μ).map id) at b
  rwa [Measure.map_id] at b

theorem linfield_cov (S : Mt r) (u v : St d (Fin r)) :
    ∫ G, linfield S u G * linfield S v G ∂(Measure.pi fun _ : Fin d => gauss (Fin r)) = trace (Sᵀ * S * ((fr u)ᵀ * fr v)) := by
  have e (G : Fin d → Fin r → ℝ) : linfield S u G * linfield S v G = ∑ p : Fin d × Fin r, ∑ q : Fin d × Fin r, (fr u * Sᵀ) p.1 p.2 * (fr v * Sᵀ) q.1 q.2 * (G p.1 p.2 * G q.1 q.2) := by
    rw [linfield_eq, linfield_eq, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have ii (p q : Fin d × Fin r) : Integrable (fun G : Fin d → Fin r → ℝ => (fr u * Sᵀ) p.1 p.2 * (fr v * Sᵀ) q.1 q.2 * (G p.1 p.2 * G q.1 q.2)) (Measure.pi fun _ : Fin d => gauss (Fin r)) := ((coord_two p.1 p.2).integrable_mul (coord_two q.1 q.2)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ii p q]
  have s (p : Fin d × Fin r) : ∫ G : Fin d → Fin r → ℝ, ∑ q : Fin d × Fin r, (fr u * Sᵀ) p.1 p.2 * (fr v * Sᵀ) q.1 q.2 * (G p.1 p.2 * G q.1 q.2) ∂(Measure.pi fun _ : Fin d => gauss (Fin r)) = (fr u * Sᵀ) p.1 p.2 * (fr v * Sᵀ) p.1 p.2 := by
    rw [integral_finsetSum _ fun q _ => ii p q]
    simp only [integral_const_mul, coord_cov, ← Prod.ext_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [s]
  have t : trace ((fr u * Sᵀ)ᵀ * (fr v * Sᵀ)) = ∑ p : Fin d × Fin r, (fr u * Sᵀ) p.1 p.2 * (fr v * Sᵀ) p.1 p.2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, trace]
    exact Finset.sum_congr rfl fun l _ => by rw [diag_apply, mul_apply]; rfl
  rw [← t, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (fr u)ᵀ, trace_mul_comm, Matrix.mul_assoc _ Sᵀ, trace_mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {Z : St d (Fin r) → Ω → ℝ} {P : Measure Ω} {c : St d (Fin r) → St d (Fin r) → ℝ}

/-- **Adding an independent linear field.** `G` has independent standard normal entries. -/
theorem GaussField.add_linear (h : GaussField Z P c) (S : Mt r) {G : Ω → Fin d → Fin r → ℝ} (hG : HasLaw G (Measure.pi fun _ : Fin d => gauss (Fin r)) P) (ind : IndepFun (fun ω u => Z u ω) G P) :
    GaussField (fun u ω => Z u ω + linfield S u (G ω)) P fun u v => c u v + trace (Sᵀ * S * ((fr u)ᵀ * fr v)) := by
  have := h.prob
  have lm (u : St d (Fin r)) : Measurable (linfield (d := d) S u) := by
    have : linfield (d := d) S u = fun G => ∑ i, ∑ l, G i l * (fr u * Sᵀ) i l := funext (linfield_eq S u)
    rw [this]; fun_prop
  have tr (φ : (Fin d → Fin r → ℝ) → ℝ) (m : Measurable φ) : ∫ ω, φ (G ω) ∂P = ∫ g, φ g ∂(Measure.pi fun _ : Fin d => gauss (Fin r)) := by
    rw [← hG.map_eq, integral_map hG.aemeasurable m.aestronglyMeasurable]
  have l2 (u : St d (Fin r)) : MemLp (linfield (d := d) S u) 2 (Measure.pi fun _ : Fin d => gauss (Fin r)) := by
    have : linfield (d := d) S u = fun G => ∑ i, ∑ l, G i l * (fr u * Sᵀ) i l := funext (linfield_eq S u)
    rw [this]
    exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun l _ => (coord_two i l).mul_const _
  have l2' (u : St d (Fin r)) : MemLp (fun ω => linfield S u (G ω)) 2 P := by
    have := l2 u
    rw [← hG.map_eq] at this
    exact this.comp_of_map hG.aemeasurable
  have l0 (u : St d (Fin r)) : ∫ ω, linfield S u (G ω) ∂P = 0 := by
    rw [tr _ (lm u)]
    simp only [linfield_eq]
    have ig (i : Fin d) (l : Fin r) : Integrable (fun G : Fin d → Fin r → ℝ => G i l * (fr u * Sᵀ) i l) (Measure.pi fun _ : Fin d => gauss (Fin r)) := ((coord_two i l).integrable one_le_two).mul_const _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ig i l]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun l _ => ig i l]
    exact Finset.sum_eq_zero fun l _ => by rw [integral_mul_const, coord_mean, zero_mul]
  have cr (u v : St d (Fin r)) : ∫ ω, Z u ω * linfield S v (G ω) ∂P = 0 := by
    have i := ind.comp (measurable_pi_apply u) (lm v)
    have m := i.integral_fun_mul_eq_mul_integral (h.sq u).aestronglyMeasurable (l2' v).aestronglyMeasurable
    refine m.trans ?_
    simp only [Function.comp_apply, h.cen, zero_mul]
  refine ⟨⟨fun I => ?_⟩, fun ω => (h.path ω).add (linfield_cont S _), fun u => ?_, fun u v => ?_⟩
  · have a := h.gaussian.hasGaussianLaw I
    have g : HasGaussianLaw G P := by
      have a : IsGaussian (gauss (Fin r)) := pi_gaussian fun _ => gaussianReal 0 1
      have : IsGaussian (Measure.pi fun _ : Fin d => gauss (Fin r)) := pi_gaussian fun _ => gauss (Fin r)
      exact hG.hasGaussianLaw
    have b := g.map_fun (linmap S fun k : I => k.1).toContinuousLinearMap
    have q : IndepFun (fun ω => I.restrict (fun u => Z u ω)) (fun ω => linmap S (fun k : I => k.1) (G ω)) P :=
      ind.comp (Finset.measurable_restrict I) (linmap S fun k : I => k.1).continuous_of_finiteDimensional.measurable
    exact iIndepFun.hasGaussianLaw_fun_add a b q
  · rw [integral_add ((h.sq u).integrable one_le_two) ((l2' u).integrable one_le_two), h.cen, l0, add_zero]
  · have e (ω : Ω) : (Z u ω + linfield S u (G ω)) * (Z v ω + linfield S v (G ω)) = Z u ω * Z v ω + (Z u ω * linfield S v (G ω) + (Z v ω * linfield S u (G ω) + linfield S u (G ω) * linfield S v (G ω))) := by ring
    have i1 : Integrable (fun ω => Z u ω * Z v ω) P := (h.sq u).integrable_mul (h.sq v)
    have i2 (u v : St d (Fin r)) : Integrable (fun ω => Z u ω * linfield S v (G ω)) P := (h.sq u).integrable_mul (l2' v)
    have i3 : Integrable (fun ω => linfield S u (G ω) * linfield S v (G ω)) P := (l2' u).integrable_mul (l2' v)
    have i4 : Integrable (fun ω => Z v ω * linfield S u (G ω) + linfield S u (G ω) * linfield S v (G ω)) P := (i2 v u).add i3
    have i5 : Integrable (fun ω => Z u ω * linfield S v (G ω) + (Z v ω * linfield S u (G ω) + linfield S u (G ω) * linfield S v (G ω))) P := (i2 u v).add i4
    simp only [e]
    rw [integral_add i1 i5, integral_add (i2 u v) i4, integral_add (i2 v u) i3, h.cov, cr, cr, tr (fun g => linfield S u g * linfield S v g) ((lm u).mul (lm v)), linfield_cov]
    ring
end GaussianCenters
#print axioms GaussianCenters.tag_cov
#print axioms GaussianCenters.GaussField.add_linear
