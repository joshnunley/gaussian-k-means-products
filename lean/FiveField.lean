import FiveRise
/-! **The random field of row sums** has a modulus of continuity whose mean does not depend on the size of the data. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mgf_grow {f : Ω → ℝ} {b c : ℝ≥0} (a : HasSubgaussianMGF f c μ) (h : (c:ℝ) ≤ b) : HasSubgaussianMGF f b μ where
  integrable_exp_mul := a.integrable_exp_mul
  mgf_le t := (a.mgf_le t).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (by norm_num)))

theorem two_side {f : Ω → ℝ} {c : ℝ≥0} (a : HasSubgaussianMGF f c μ) {t : ℝ} (ht : 0 ≤ t) : μ.real {z | t ≤ |f z|} ≤ 2 * Real.exp (-t ^ 2 / (2 * c)) := by
  rw [two_mul]
  exact (measureReal_mono fun z hz => le_abs.mp (show t ≤ |f z| from hz)).trans ((measureReal_union_le _ _).trans (add_le_add (a.measure_ge_le ht) (a.neg.measure_ge_le ht)))

theorem rows_mgf {f : Ω → ℝ} {c : ℝ≥0} (hf : Measurable f) (a : HasSubgaussianMGF f c μ) (n : ℕ) :
    HasSubgaussianMGF (fun z : Fin n → Ω => ∑ i, f (z i)) (∑ _ : Fin n, c) (Measure.pi fun _ => μ) := by
  have hi := iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) fun _ => hf.aemeasurable
  refine HasSubgaussianMGF.sum_of_iIndepFun hi (c := fun _ => c) fun i _ => ?_
  have he := measurePreserving_eval (fun _ : Fin n => μ) i
  have ha := a
  rw [← he.map_eq] at ha
  exact HasSubgaussianMGF.of_map he.measurable.aemeasurable ha

namespace Heavy
theorem self {W : Ω → ℝ} (h : Heavy W μ) : Integrable W μ := by
  refine ((h.int (1 / 8) (by norm_num) le_rfl).const_mul 8).mono' h.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.pos x)]
  linarith [Real.add_one_le_exp (1 / 8 * W x)]

theorem mean_le {W : Ω → ℝ} (h : Heavy W μ) : ∫ x, W x ∂μ ≤ 9 := by
  have a := integral_mono (h.self.const_mul (1 / 12)) ((h.int (1 / 12) (by norm_num) (by norm_num)).sub (integrable_const 1)) fun x => by
    simp only [Pi.sub_apply]; linarith [Real.add_one_le_exp (1 / 12 * W x)]
  simp only [Pi.sub_apply] at a
  rw [integral_const_mul, integral_sub (h.int (1 / 12) (by norm_num) (by norm_num)) (integrable_const 1)] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  have b := h.le (1 / 12) (by norm_num) (by norm_num)
  have c : Real.exp (6 * (1 / 12)) ≤ 7 / 4 := by
    have e : Real.exp (6 * (1 / 12)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    refine abs_le_of_sq_le_sq' (a := Real.exp (6 * (1 / 12))) ?_ (by norm_num) |>.2
    rw [e]; linarith [Real.exp_one_lt_d9]
  linarith
end Heavy

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {d m n : ℕ} {K : ℝ}

/-- Row values which move with the linear forms of the parameter. -/
structure Slide (K : ℝ) (ν : Measure Y) (V : Pr d m → Y × (Fin d → ℝ) → ℝ) : Prop where
  meas : ∀ a, Measurable (V a)
  int : ∀ a, Integrable (V a) (ν.prod (gauss (Fin d)))
  le : ∀ a b p, |V a p - V b p| ≤ K * (‖cross (a - b) p.2‖ + ‖a - b‖)

/-- The mean of a row value. -/
def rowmean (ν : Measure Y) (V : Pr d m → Y × (Fin d → ℝ) → ℝ) (a : Pr d m) : ℝ := ∫ p, V a p ∂ν.prod (gauss (Fin d))

/-- The normalized field. -/
def fld (ν : Measure Y) (V : Pr d m → Y × (Fin d → ℝ) → ℝ) (z : Fin n → Y × (Fin d → ℝ)) (a : Pr d m) : ℝ :=
  (√((n:ℝ) * d))⁻¹ * ∑ i, (V a (z i) - rowmean ν V a)

variable {V : Pr d m → Y × (Fin d → ℝ) → ℝ}

namespace Slide
theorem wide (h : Slide K ν V) {a b : Pr d m} (ne : 0 < ‖a - b‖) (p : Y × (Fin d → ℝ)) : |V a p - V b p| ≤ K * ‖a - b‖ * √(rush (a - b) p) := by
  rw [rush, Real.sqrt_sq (by positivity)]
  refine (h.le a b p).trans_eq ?_
  field_simp

theorem mean_near (h : Slide K ν V) (K0 : 0 ≤ K) (a b : Pr d m) : |rowmean ν V a - rowmean ν V b| ≤ 5 * K * ‖a - b‖ := by
  rcases (norm_nonneg (a - b)).eq_or_lt with e | ne
  · have : a = b := sub_eq_zero.mp (norm_eq_zero.mp e.symm)
    rw [this]; simp
  have hv := rush_heavy (ν := ν) ne
  rw [rowmean, rowmean, ← integral_sub (h.int a) (h.int b)]
  have q := norm_integral_le_of_norm_le (f := fun p => V a p - V b p) (((integrable_const (1:ℝ)).add hv.self).const_mul (K * ‖a - b‖ / 2)) (Eventually.of_forall fun p => by
    refine (h.wide ne p).trans ?_
    have w := hv.pos p
    have s : √(rush (a - b) p) ≤ (1 + rush (a - b) p) / 2 := by nlinarith [Real.sq_sqrt w, sq_nonneg (√(rush (a - b) p) - 1)]
    calc _ ≤ K * ‖a - b‖ * ((1 + rush (a - b) p) / 2) := mul_le_mul_of_nonneg_left s (by positivity)
      _ = _ := by simp only [Pi.add_apply]; ring)
  refine q.trans ?_
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hv.self]
  simp only [integral_const, probReal_univ, one_smul]
  have := mul_le_mul_of_nonneg_left hv.mean_le (show 0 ≤ K * ‖a - b‖ / 2 by positivity)
  linarith

/-- One row. -/
theorem row_sub (h : Slide K ν V) (K0 : 0 ≤ K) (a b : Pr d m) :
    HasSubgaussianMGF (fun p => (V a p - rowmean ν V a) - (V b p - rowmean ν V b)) (16 * (6 * K * ‖a - b‖) ^ 2).toNNReal (ν.prod (gauss (Fin d))) := by
  rcases (norm_nonneg (a - b)).eq_or_lt with e | ne
  · have : a = b := sub_eq_zero.mp (norm_eq_zero.mp e.symm)
    rw [this]
    simp only [sub_self, norm_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.toNNReal_zero]
    exact HasSubgaussianMGF.fun_zero
  have hv := rush_heavy (ν := ν) ne
  refine sub_of_heavy hv (((h.meas a).sub_const _).sub ((h.meas b).sub_const _)) ?_ fun p => ?_
  · have i (c : Pr d m) : Integrable (fun p => V c p - rowmean ν V c) (ν.prod (gauss (Fin d))) := (h.int c).sub (integrable_const _)
    have z (c : Pr d m) : ∫ p, (V c p - rowmean ν V c) ∂ν.prod (gauss (Fin d)) = 0 := by
      rw [integral_sub (h.int c) (integrable_const _)]; simp [rowmean]
    change ∫ p, ((V a p - rowmean ν V a) - (V b p - rowmean ν V b)) ∂ν.prod (gauss (Fin d)) = 0
    rw [integral_sub (i a) (i b), z, z, sub_zero]
  · have w := hv.pos p
    have s1 : 1 ≤ √(rush (a - b) p) := by
      rw [rush, Real.sqrt_sq (by positivity)]; have : 0 ≤ ‖cross (a - b) p.2‖ / ‖a - b‖ := by positivity
      linarith
    have q : |(V a p - rowmean ν V a) - (V b p - rowmean ν V b)| ≤ 6 * K * ‖a - b‖ * √(rush (a - b) p) := by
      have e : (V a p - rowmean ν V a) - (V b p - rowmean ν V b) = (V a p - V b p) - (rowmean ν V a - rowmean ν V b) := by ring
      rw [e]
      refine (abs_sub _ _).trans ((add_le_add (h.wide ne p) (h.mean_near K0 a b)).trans ?_)
      have := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 5 * K * ‖a - b‖ by positivity)
      linarith
    have := pow_le_pow_left₀ (abs_nonneg _) q 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt w] at this

theorem fld_meas (h : Slide K ν V) (a : Pr d m) : Measurable fun z : Fin n → Y × (Fin d → ℝ) => fld ν V z a :=
  (Finset.measurable_fun_sum _ fun i _ => ((h.meas a).comp (measurable_pi_apply i)).sub_const _).const_mul _

theorem mean_cont (h : Slide K ν V) (K0 : 0 ≤ K) : Continuous (rowmean ν V) := by
  refine (LipschitzWith.of_dist_le_mul (K := (5 * K).toNNReal) fun a b => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact h.mean_near K0 a b

theorem cont (h : Slide K ν V) (p : Y × (Fin d → ℝ)) : Continuous fun a => V a p := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  have c : Continuous fun a : Pr d m => K * (‖cross (a - b) p.2‖ + ‖a - b‖) := by
    have : Continuous fun a : Pr d m => cross a p.2 := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
      change Continuous fun a : Pr d m => ∑ i, a (i, j) * p.2 i
      fun_prop
    have := (this.comp (continuous_id.sub (continuous_const (y := b)))).norm
    simp only [Function.comp_def] at this
    fun_prop
  have z := c.tendsto b
  have e : K * (‖cross (b - b) p.2‖ + ‖b - b‖) = 0 := by
    have : cross (0 : Pr d m) p.2 = 0 := by ext j; rw [cross_apply]; simp [dotProduct]
    rw [sub_self, this]; simp
  rw [e] at z
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun a => h.le a b p) z)

theorem fld_cont (h : Slide K ν V) (K0 : 0 ≤ K) (z : Fin n → Y × (Fin d → ℝ)) : Continuous (fld ν V z) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ => (h.cont (z i)).sub (h.mean_cont K0))

/-- **Increments of the field.** -/
theorem fld_sub (h : Slide K ν V) (K0 : 0 ≤ K) (n0 : 0 < n) (d0 : 0 < d) (a b : Pr d m) :
    HasSubgaussianMGF (fun z : Fin n → Y × (Fin d → ℝ) => fld ν V z a - fld ν V z b) ((24 * K * ‖a - b‖) ^ 2 / d).toNNReal (rowlaw ν n d) := by
  have s := (rows_mgf (((h.meas a).sub_const _).sub ((h.meas b).sub_const _)) (h.row_sub K0 a b) n).const_mul (√((n:ℝ) * d))⁻¹
  have e : (fun z : Fin n → Y × (Fin d → ℝ) => fld ν V z a - fld ν V z b) = fun z => (√((n:ℝ) * d))⁻¹ * ∑ i, ((V a (z i) - rowmean ν V a) - (V b (z i) - rowmean ν V b)) := by
    funext z; rw [fld, fld, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [e]
  refine mgf_grow s ?_
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  change (√((n:ℝ) * d))⁻¹ ^ 2 * ((∑ _ : Fin n, (16 * (6 * K * ‖a - b‖) ^ 2).toNNReal : ℝ≥0) : ℝ) ≤ _
  rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
  refine le_of_eq ?_
  field_simp
  ring

/-- The normalized field has Gaussian tails. -/
theorem tails (h : Slide K ν V) (K0 : 0 < K) (n0 : 0 < n) (d0 : 0 < d) (m0 : 0 < m) (A : Set (Pr d m)) :
    Cover.Tails (fun (z : Fin n → Y × (Fin d → ℝ)) a => (24 * K * √m)⁻¹ * fld ν V z a) A (rowlaw ν n d) (d * m) := by
  intro x _ y _ r B hr r0 B0
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have m1 : (0:ℝ) < m := Nat.cast_pos.mpr m0
  have s := (h.fld_sub K0.le n0 d0 x y).const_mul (24 * K * √m)⁻¹
  have s2 : HasSubgaussianMGF (fun z : Fin n → Y × (Fin d → ℝ) => (24 * K * √m)⁻¹ * (fld ν V z x - fld ν V z y)) (r ^ 2 / (d * m)).toNNReal (rowlaw ν n d) := by
    refine mgf_grow s ?_
    change (24 * K * √m)⁻¹ ^ 2 * (((24 * K * ‖x - y‖) ^ 2 / d).toNNReal : ℝ) ≤ _
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity), inv_pow, mul_pow, Real.sq_sqrt m1.le]
    have q : ‖x - y‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by rwa [← dist_eq_norm]) 2
    calc _ = ‖x - y‖ ^ 2 / (d * m) := by field_simp
      _ ≤ _ := by gcongr
  have t := two_side s2 (mul_nonneg r0.le B0)
  rw [Real.coe_toNNReal _ (by positivity)] at t
  simp only [mul_sub] at t
  refine t.trans_eq (congrArg (fun z => 2 * Real.exp z) ?_)
  push_cast
  field_simp

/-- **The modulus of the field.** -/
theorem modulus (K0 : 0 < K) (m0 : 0 < m) {τ : ℝ} (hτ : 0 < τ) : ∃ ε : ℝ, 0 < ε ∧ ∀ (d n : ℕ), 0 < d → 0 < n → ∀ V : Pr d m → Y × (Fin d → ℝ) → ℝ, Slide K ν V →
    ∃ g : (Fin n → Y × (Fin d → ℝ)) → ℝ, Integrable g (rowlaw ν n d) ∧ (∀ z, 0 ≤ g z) ∧ ∫ z, g z ∂rowlaw ν n d ≤ τ ∧
      ∀ᵐ z ∂rowlaw ν n d, ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → dist a b ≤ ε → |fld ν V z a - fld ν V z b| ≤ g z := by
  have m1 : (0:ℝ) < m := Nat.cast_pos.mpr m0
  set c := 24 * K * √m with hc
  have c0 : 0 < c := by positivity
  obtain ⟨r, L, r0, r1, L1, hl, hb⟩ := exists_radius (show 0 < τ / c by positivity)
  refine ⟨r, r0, fun d n d0 n0 V h => ?_⟩
  have N : Module.finrank ℝ (Pr d m) = d * m := by rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨g, g1, g2, g3, g4⟩ := modulus_mean (A := {a : Pr d m | ‖a‖ ≤ 1}) (fun x hx => hx) (fun z => (h.fld_cont K0.le z).const_mul c⁻¹) (fun a => (h.fld_meas a).const_mul c⁻¹) N (Nat.mul_pos d0 m0) (h.tails K0 n0 d0 m0 _) r0 r1 L1 hl
  refine ⟨fun z => c * g z, g1.const_mul c, fun z => mul_nonneg c0.le (g2 z), ?_, ?_⟩
  · rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left (g3.trans hb) c0.le
    rwa [mul_div_cancel₀ _ c0.ne'] at this
  · filter_upwards [g4] with z hz a b ha hb hab
    have := hz a ha b hb hab
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr c0), inv_mul_le_iff₀ c0] at this
    exact this
end Slide
end GaussianCenters
#print axioms GaussianCenters.Slide.modulus
