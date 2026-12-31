import FiveExists
import FiveFrames
/-! **The Gaussian fields of Lemma 3 and Proposition 4 exist**: on the frames in any dimension `d ≥ r` there is a centered Gaussian field
with continuous paths and covariance `ξ(QᵀV)`, together with an independent matrix of independent standard normal entries. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r d : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C K L : ℝ}

/-- Increments of a row function in the mean square. -/
theorem Slide.square {V : Pr d r → Y × (Fin d → ℝ) → ℝ} (h : Slide K ν V) (a b : Pr d r) :
    MemLp (fun p => V a p - V b p) 2 (ν.prod (gauss (Fin d))) ∧ ∫ p, (V a p - V b p) ^ 2 ∂ν.prod (gauss (Fin d)) ≤ (K * 3 * ‖a - b‖) ^ 2 := by
  rcases (norm_nonneg (a - b)).eq_or_lt with q | ne
  · have : a = b := sub_eq_zero.mp (norm_eq_zero.mp q.symm)
    rw [this]; simp
  have hv := rush_heavy (ν := ν) ne
  have m : Measurable fun p => V a p - V b p := (h.meas a).sub (h.meas b)
  have le (p : Y × (Fin d → ℝ)) : (V a p - V b p) ^ 2 ≤ (K * ‖a - b‖) ^ 2 * rush (a - b) p := by
    have w := h.wide ne p
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) w 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (hv.pos p)]
  have i : Integrable (fun p => (V a p - V b p) ^ 2) (ν.prod (gauss (Fin d))) := (hv.self.const_mul ((K * ‖a - b‖) ^ 2)).mono' (m.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le p)
  refine ⟨(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr i, ?_⟩
  refine (integral_mono i (hv.self.const_mul _) le).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hv.mean_le (sq_nonneg _)).trans_eq ?_
  ring

/-- **Existence** of the field with the covariance of one row. -/
theorem row_field [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (hr : 0 < r) (hd : r ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : St d (Fin r) → Ω → ℝ), (∀ u, Measurable (Z u)) ∧ GaussField Z P (rowcov F ν) := by
  have sl := turn_slide (ν := ν) (d := d) h hL L0.le
  have K0 : 0 < L * √r := mul_pos L0 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
  have two (a : Pr d r) : MemLp (turnval (d := d) F a) 2 (ν.prod (gauss (Fin d))) := by
    have z : MemLp (turnval (d := d) F 0) 2 (ν.prod (gauss (Fin d))) := by
      refine (memLp_const C).mono' (sl.meas 0).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      have c : cross (0 : Pr d r) p.2 = 0 := by ext j; rw [cross_apply]; simp [dotProduct]
      refine (h.le p.1 _).trans_eq ?_
      rw [c, smul_zero, toLp_ofLp, norm_zero, add_zero, mul_one]
    have := (sl.square a 0).1.add z
    refine this.ae_eq (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, sub_add_cancel]
  let φ (a : Pr d r) : Lp ℝ 2 (ν.prod (gauss (Fin d))) := (two a).toLp (turnval F a)
  have ip (a b : Pr d r) : ⟪φ a, φ b⟫ = ∫ p, turnval F a p * turnval F b p ∂ν.prod (gauss (Fin d)) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(two a).coeFn_toLp, (two b).coeFn_toLp] with p h1 h2
    simp only [φ]
    rw [h1, h2]; simp [mul_comm]
  have lip (a b : Pr d r) : ‖φ a - φ b‖ ≤ L * √r * 3 * ‖a - b‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine le_trans (le_of_eq ?_) (sl.square a b).2
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((two a).sub (two b)).coeFn_toLp] with p h1
    rw [h1]; simp [sq]
  have cφ : Continuous φ := by
    refine (LipschitzWith.of_dist_le_mul (K := (L * √r * 3).toNNReal) fun a b => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]; exact lip a b
  have fin : 0 < Module.finrank ℝ (Pr d r) := by
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_pos (hr.trans_le hd) hr
  obtain ⟨Ω, i1, P, i2, Z, mZ, g⟩ := exists_field (φ := φ) (p := point (d := d) (r := r)) (K := L * √r * 3) (by positivity) lip cφ point_cont (fun u => (point_norm hr u).le) fin
  refine ⟨Ω, i1, P, i2, Z, mZ, ?_⟩
  have c : (fun s t : St d (Fin r) => ⟪φ (point s), φ (point t)⟫) = rowcov F ν := by
    funext u v
    rw [ip, rowcov]
    simp only [turn_point hr]
  rw [← c]; exact g

/-- **Existence** of the field `Z` with covariance `ξ(QᵀV)`. -/
theorem field_exists (h : Simplex r e) (hd : r ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : St d (Fin r) → Ω → ℝ), (∀ u, Measurable (Z u)) ∧ GaussField Z P (xicov e) := by
  obtain ⟨Ω, i1, P, i2, Z, mZ, g⟩ := row_field (ν := Measure.dirac ()) (d := d) (crest_loose h) (fun _ => crest_lip h) one_pos h.pos hd
  refine ⟨Ω, i1, P, i2, Z, mZ, ?_⟩
  have c : rowcov (plain (crestrow e)) (Measure.dirac ()) = (xicov e : St d (Fin r) → St d (Fin r) → ℝ) := by
    funext u v; exact plain_row h hd u v
  rw [← c]; exact g

/-- **Existence** of the pair `(Z, G)`. -/
theorem mark_exists (h : Simplex r e) (hd : r ≤ d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Z : St d (Fin r) → Ω → ℝ) (G : Ω → Fin d → Fin r → ℝ), MarkField e Z G P := by
  obtain ⟨Ω, i1, P, i2, Z, mZ, g⟩ := field_exists h hd
  let Q : Measure (Fin d → Fin r → ℝ) := Measure.pi fun _ : Fin d => gauss (Fin r)
  have f1 : MeasurePreserving (Prod.fst : Ω × (Fin d → Fin r → ℝ) → Ω) (P.prod Q) P := measurePreserving_fst
  have f2 : MeasurePreserving (Prod.snd : Ω × (Fin d → Fin r → ℝ) → (Fin d → Fin r → ℝ)) (P.prod Q) Q := measurePreserving_snd
  have tr (ψ : Ω → ℝ) (m : Measurable ψ) : ∫ q, ψ q.1 ∂P.prod Q = ∫ ω, ψ ω ∂P := by
    rw [← f1.map_eq, integral_map f1.measurable.aemeasurable m.aestronglyMeasurable, f1.map_eq]
  refine ⟨Ω × (Fin d → Fin r → ℝ), inferInstance, P.prod Q, inferInstance, fun u q => Z u q.1, fun q => q.2, ⟨⟨fun I => ?_⟩, fun q => g.path q.1, fun u => ?_, fun u v => ?_⟩, ⟨measurable_snd.aemeasurable, f2.map_eq⟩, ?_⟩
  · have a := (g.gaussian.hasGaussianLaw I).isGaussian_map
    have m : Measurable fun ω => I.restrict fun u => Z u ω := measurable_pi_lambda _ fun u => mZ _
    refine ⟨?_⟩
    have q : (P.prod Q).map (fun q => I.restrict fun u => Z u q.1) = P.map (fun ω => I.restrict fun u => Z u ω) := by
      rw [← f1.map_eq, Measure.map_map m f1.measurable, f1.map_eq]; rfl
    exact q ▸ a
  · rw [tr _ (mZ u)]; exact g.cen u
  · rw [tr (fun ω => Z u ω * Z v ω) ((mZ u).mul (mZ v))]; exact g.cov u v
  · exact indepFun_prod (X := fun ω u => Z u ω) (Y := fun G : Fin d → Fin r → ℝ => G) (measurable_pi_lambda _ mZ) measurable_id
end GaussianCenters
#print axioms GaussianCenters.mark_exists
#print axioms GaussianCenters.field_exists
