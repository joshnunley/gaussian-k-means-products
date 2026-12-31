import FiveConc
import PursuitNet
/-! **Rows far out in one direction** carry little weight, uniformly over all directions. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d : ℕ} {ψ : ℝ → ℝ}

/-- The size of a function of one linear form over all rows. -/
def bulk (ψ : ℝ → ℝ) (X : Fin n → Fin d → ℝ) (v : Ev d) : ℝ := ‖(toLp 2 fun l => ψ (X l ⬝ᵥ v.ofLp) : Ev n)‖

theorem bulk_nonneg (ψ : ℝ → ℝ) (X : Fin n → Fin d → ℝ) (v : Ev d) : 0 ≤ bulk ψ X v := norm_nonneg _

theorem bulk_sq (ψ : ℝ → ℝ) (X : Fin n → Fin d → ℝ) (v : Ev d) : bulk ψ X v ^ 2 = ∑ l, ψ (X l ⬝ᵥ v.ofLp) ^ 2 := by
  rw [bulk, EuclideanSpace.real_norm_sq_eq]

theorem dot_le (x : Fin d → ℝ) (v : Ev d) : |x ⬝ᵥ v.ofLp| ≤ ‖(toLp 2 x : Ev d)‖ * ‖v‖ := by
  have := abs_real_inner_le_norm v (toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simp only [star_trivial] at this
  rwa [mul_comm]

/-- Dependence on the data. -/
theorem bulk_data (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) {v : Ev d} (hv : ‖v‖ ≤ 1) (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    bulk ψ (fold x) v ≤ bulk ψ (fold y) v + ‖x - y‖ := by
  have t := norm_le_norm_add_norm_sub' (toLp 2 fun l => ψ (fold x l ⬝ᵥ v.ofLp) : Ev n) (toLp 2 fun l => ψ (fold y l ⬝ᵥ v.ofLp))
  refine t.trans (add_le_add le_rfl ?_)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [fold_norm, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun l _ => ?_
  have a : |ψ (fold x l ⬝ᵥ v.ofLp) - ψ (fold y l ⬝ᵥ v.ofLp)| ≤ ‖(toLp 2 (fold x l - fold y l) : Ev d)‖ := by
    refine (h _ _).trans ?_
    rw [← sub_dotProduct]
    exact (dot_le _ v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs] at this
  simpa using this

/-- Dependence on the direction. -/
theorem bulk_move (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) (X : Fin n → Fin d → ℝ) (v w : Ev d) : bulk ψ X v ≤ bulk ψ X w + bulk id X (v - w) := by
  have t := norm_le_norm_add_norm_sub' (toLp 2 fun l => ψ (X l ⬝ᵥ v.ofLp) : Ev n) (toLp 2 fun l => ψ (X l ⬝ᵥ w.ofLp))
  refine t.trans (add_le_add le_rfl ?_)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [← bulk, bulk_sq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun l _ => ?_
  have a := h (X l ⬝ᵥ v.ofLp) (X l ⬝ᵥ w.ofLp)
  rw [← dotProduct_sub] at a
  have := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, sq_abs] at this
  simpa using this

theorem bulk_scale (X : Fin n → Fin d → ℝ) (c : ℝ) (v : Ev d) : bulk id X (c • v) = |c| * bulk id X v := by
  have e : (toLp 2 fun l => id (X l ⬝ᵥ (c • v).ofLp) : Ev n) = c • toLp 2 fun l => id (X l ⬝ᵥ v.ofLp) := by
    ext l; simp
  rw [bulk, e, norm_smul, Real.norm_eq_abs, bulk]

theorem bulk_cont (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) (v : Ev d) : Measurable fun X : Fin n → Fin d → ℝ => bulk ψ X v := by
  have c : Continuous ψ := (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa [Real.dist_eq] using h a b).continuous
  unfold bulk
  refine Continuous.measurable ?_
  have : ∀ l : Fin n, Continuous fun X : Fin n → Fin d → ℝ => X l ⬝ᵥ v.ofLp := fun l => by unfold dotProduct; fun_prop
  exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => c.comp (this l))).norm

/-- A linear form of one row. -/
theorem form_law {v : Ev d} (hv : ‖v‖ = 1) : MeasurePreserving (fun x : Fin d → ℝ => x ⬝ᵥ v.ofLp) (gauss (Fin d)) (gaussianReal 0 1) := by
  refine ⟨by unfold dotProduct; fun_prop, ?_⟩
  have e : (stdGaussian (Ev d)).map (fun z => ⟪v, z⟫) = gaussianReal 0 1 := by
    change (stdGaussian (Ev d)).map (InnerProductSpace.toDual ℝ (Ev d) v) = _
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
    simp [hv]
  rw [← e, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable]
  refine congrArg (fun k => Measure.map k (gauss (Fin d))) (funext fun x => ?_)
  simp [EuclideanSpace.inner_eq_star_dotProduct]

theorem sq_int (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) : Integrable (fun x => ψ x ^ 2) (gaussianReal 0 1) := by
  have c : Continuous ψ := (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by simpa [Real.dist_eq] using h a b).continuous
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
    simpa using this
  refine ((i2.const_mul 2).add (integrable_const (2 * ψ 0 ^ 2))).mono' (c.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have a := h x 0
  rw [sub_zero] at a
  have := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [sq_abs, sq_abs] at this
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (ψ x - 2 * ψ 0)]

theorem bulk_mean (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) {v : Ev d} (hv : ‖v‖ = 1) :
    Integrable (fun X : Fin n → Fin d → ℝ => bulk ψ X v ^ 2) (datalaw n d) ∧ ∫ X, bulk ψ X v ^ 2 ∂datalaw n d = n * ∫ x, ψ x ^ 2 ∂gaussianReal 0 1 := by
  have i := sq_int h
  have one (l : Fin n) : MeasurePreserving (fun X : Fin n → Fin d → ℝ => X l ⬝ᵥ v.ofLp) (datalaw n d) (gaussianReal 0 1) := (form_law hv).comp (measurePreserving_eval _ l)
  have j (l : Fin n) : Integrable (fun X : Fin n → Fin d → ℝ => ψ (X l ⬝ᵥ v.ofLp) ^ 2) (datalaw n d) := (one l).integrable_comp_of_integrable i
  simp only [bulk_sq]
  refine ⟨integrable_finsetSum _ fun l _ => j l, ?_⟩
  rw [integral_finsetSum _ fun l _ => j l]
  have k (l : Fin n) : ∫ X : Fin n → Fin d → ℝ, ψ (X l ⬝ᵥ v.ofLp) ^ 2 ∂datalaw n d = ∫ x, ψ x ^ 2 ∂gaussianReal 0 1 := by
    rw [← (one l).map_eq, integral_map (one l).measurable.aemeasurable]
    rw [(one l).map_eq]; exact i.aestronglyMeasurable
  simp only [k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **One direction.** -/
theorem bulk_tail (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) {v : Ev d} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (datalaw n d).real {X | √(n * ∫ x, ψ x ^ 2 ∂gaussianReal 0 1) + t ≤ bulk ψ X v} ≤ Real.exp (-t ^ 2 / 5) := by
  have m : Measurable (fold (n := n) (d := d)) := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
    unfold fold; fun_prop
  have mb := bulk_cont (n := n) h v
  have lip : LipschitzWith 1 fun x : EuclideanSpace ℝ (Fin n × Fin d) => bulk ψ (fold x) v := LipschitzWith.of_le_add_mul _ fun x y => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]; exact bulk_data h hv.le x y
  have c := gaussian_concentration lip
  have v5 : (((Real.pi ^ 2 / 4).toNNReal * 1 ^ 2 : ℝ≥0) : ℝ) ≤ ((5 / 2 : ℝ≥0) : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have s := (mgf_grow c v5).measure_ge_le ht
  have e : ∫ x, bulk ψ (fold x) v ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin d)) = ∫ X, bulk ψ X v ∂datalaw n d := by
    rw [← fold_law, integral_map m.aemeasurable mb.aestronglyMeasurable]
  obtain ⟨i2, e2⟩ := bulk_mean (n := n) h hv
  have le : ∫ X, bulk ψ X v ∂datalaw n d ≤ √(n * ∫ x, ψ x ^ 2 ∂gaussianReal 0 1) := by
    rw [← e2]
    refine Real.le_sqrt_of_sq_le ?_
    have p := (memLp_two_iff_integrable_sq mb.aestronglyMeasurable).mpr i2
    have vv := variance_nonneg (fun X : Fin n → Fin d → ℝ => bulk ψ X v) (datalaw n d)
    rw [variance_eq_sub p] at vv
    simp only [Pi.pow_apply] at vv
    linarith
  rw [e] at s
  rw [← fold_law, map_measureReal_apply m (measurableSet_le measurable_const mb)]
  refine (measureReal_mono fun x hx => ?_).trans (s.trans_eq ?_)
  · have : √(n * ∫ x, ψ x ^ 2 ∂gaussianReal 0 1) + t ≤ bulk ψ (fold x) v := hx
    change t ≤ bulk ψ (fold x) v - ∫ X, bulk ψ X v ∂datalaw n d
    linarith
  · congr 1; push_cast; ring

/-- The part of a number above a level. -/
def above (R x : ℝ) : ℝ := max (x - R) 0

theorem above_lip (R a b : ℝ) : |above R a - above R b| ≤ |a - b| := by
  unfold above
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  congr 1; ring

theorem above_small {τ : ℝ} (hτ : 0 < τ) : ∃ R : ℝ, 0 < R ∧ ∫ x, above R x ^ 2 ∂gaussianReal 0 1 < τ := by
  have l : Tendsto (fun R : ℝ => ∫ x, above R x ^ 2 ∂gaussianReal 0 1) atTop (𝓝 (∫ _, 0 ∂gaussianReal 0 1)) := by
    have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
      simpa using this
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ 2) ?_ ?_ i2 ?_
    · exact Eventually.of_forall fun R => (sq_int (above_lip R)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), above]
      rcases le_total (x - R) 0 with k | k
      · rw [max_eq_right k, zero_pow two_ne_zero]; exact sq_nonneg x
      · rw [max_eq_left k]; exact pow_le_pow_left₀ k (by linarith) 2
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop x] with R hR
      rw [above, max_eq_right (by linarith)]; norm_num
  rw [integral_zero] at l
  obtain ⟨R, h1, h2⟩ := ((l.eventually (gt_mem_nhds hτ)).and (eventually_gt_atTop 0)).exists
  exact ⟨R, h2, h1⟩

/-- **All directions at once.** -/
theorem bulk_all (h : ∀ a b, |ψ a - ψ b| ≤ |a - b|) {ζ : ℝ} (hζ : 0 < ζ) (h1 : ζ ≤ 1 / 2) :
    (datalaw n d).real {X | ∃ v : Ev d, ‖v‖ = 1 ∧ √n * (√(∫ x, ψ x ^ 2 ∂gaussianReal 0 1) + 5 * ζ) < bulk ψ X v} ≤ 2 * (1 + 2 / ζ) ^ d * Real.exp (-(ζ ^ 2 * n) / 5) := by
  obtain ⟨N, N1, N2, N3⟩ := exists_net (E := Ev d) (R := 1) zero_le_one hζ (S := {v | ‖v‖ = 1}) fun v hv => le_of_eq hv
  rw [mul_one, finrank_euclideanSpace, Fintype.card_fin] at N3
  set q := Real.exp (-(ζ ^ 2 * n) / 5) with hq
  have g1 (φ : ℝ → ℝ) (hφ : ∀ a b, |φ a - φ b| ≤ |a - b|) : (datalaw n d).real (⋃ v ∈ N, {X : Fin n → Fin d → ℝ | √(n * ∫ x, φ x ^ 2 ∂gaussianReal 0 1) + ζ * √n ≤ bulk φ X v}) ≤ (1 + 2 / ζ) ^ d * q := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun v hv => bulk_tail hφ (N1 v hv) (show 0 ≤ ζ * √n by positivity)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), neg_div, ← neg_div]
    exact mul_le_mul_of_nonneg_right N3 (by positivity)
  have id1 : ∫ x : ℝ, id x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at this
    simpa using this
  refine (measureReal_mono (s₂ := (⋃ v ∈ N, {X : Fin n → Fin d → ℝ | √(n * ∫ x, ψ x ^ 2 ∂gaussianReal 0 1) + ζ * √n ≤ bulk ψ X v}) ∪ (⋃ v ∈ N, {X : Fin n → Fin d → ℝ | √(n * ∫ x : ℝ, id x ^ 2 ∂gaussianReal 0 1) + ζ * √n ≤ bulk id X v})) ?_).trans ((measureReal_union_le _ _).trans ((add_le_add (g1 ψ h) (g1 id fun _ _ => le_rfl)).trans_eq (by ring)))
  rintro X ⟨v, hv, big⟩
  by_contra out
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, not_or, not_exists, not_and, not_le, id1, mul_one] at out
  obtain ⟨o1, o2⟩ := out
  have s0 := Real.sqrt_nonneg (n:ℝ)
  -- the operator norm
  have ex : ∃ w : Ev d, ‖w‖ = 1 ∧ ∀ u : Ev d, ‖u‖ = 1 → bulk id X u ≤ bulk id X w := by
    have comp : IsCompact {w : Ev d | ‖w‖ = 1} := by
      have := isCompact_sphere (0 : Ev d) 1
      have e : {w : Ev d | ‖w‖ = 1} = Metric.sphere 0 1 := by ext w; rw [mem_sphere_zero_iff_norm]; rfl
      rwa [e]
    have ct : Continuous fun w : Ev d => bulk id X w := by
      unfold bulk
      exact ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => by simp only [id]; unfold dotProduct; fun_prop)).norm
    obtain ⟨w, w1, w2⟩ := comp.exists_isMaxOn ⟨v, hv⟩ ct.continuousOn
    exact ⟨w, w1, fun u hu => w2 hu⟩
  obtain ⟨w, w1, w2⟩ := ex
  have close (u : Ev d) (hu : ‖u‖ = 1) (y : Ev d) (hy : dist u y ≤ ζ) : bulk id X (u - y) ≤ ζ * bulk id X w := by
    rcases (norm_nonneg (u - y)).eq_or_lt with e | ne
    · have z : u - y = 0 := norm_eq_zero.mp e.symm
      have := bulk_scale X 0 w
      rw [zero_smul, abs_zero, zero_mul] at this
      rw [z, this]
      exact mul_nonneg hζ.le (bulk_nonneg _ _ _)
    · have k : u - y = ‖u - y‖ • (‖u - y‖⁻¹ • (u - y)) := by rw [smul_smul, mul_inv_cancel₀ ne.ne', one_smul]
      have b := w2 (‖u - y‖⁻¹ • (u - y)) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ne.ne'])
      rw [k, bulk_scale, abs_norm]
      rw [dist_eq_norm] at hy
      exact mul_le_mul hy b (bulk_nonneg _ _ _) hζ.le
  have opn : bulk id X w ≤ 3 * √n := by
    obtain ⟨y, y1, y2⟩ := N2 w w1
    have a := bulk_move (ψ := id) (fun _ _ => le_rfl) X w y
    have b := o2 y y1
    have c := close w w1 y y2
    have e := mul_le_mul_of_nonneg_right h1 (bulk_nonneg id X w)
    have f := mul_le_mul_of_nonneg_right h1 s0
    linarith
  obtain ⟨y, y1, y2⟩ := N2 v hv
  have a := bulk_move h X v y
  have b := o1 y y1
  have c := close v hv y y2
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at b
  have e := mul_le_mul_of_nonneg_left opn hζ.le
  have f : 0 ≤ ζ * √n := by positivity
  linarith

/-- The bound of the net argument vanishes when there are many more rows than columns. -/
theorem net_zero {c b : ℝ} (hc : 1 ≤ c) (hb : 0 < b) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) :
    Tendsto (fun k => c ^ d k * Real.exp (-(b * n k))) atTop (𝓝 0) := by
  have a : Tendsto (fun k => (d k : ℝ) * (b * ((n k : ℝ) / d k) + -Real.log c)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hd).atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _ (hn.const_mul_atTop hb))
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp a).congr' ?_
  filter_upwards [hd.eventually_gt_atTop 0] with k hk
  have dk : (0:ℝ) < d k := Nat.cast_pos.mpr hk
  have e : -((d k : ℝ) * (b * ((n k : ℝ) / d k) + -Real.log c)) = d k * Real.log c + -(b * n k) := by field_simp; ring
  rw [Function.comp_apply, e, Real.exp_add, mul_comm (d k : ℝ), Real.exp_mul, Real.exp_log (by linarith), Real.rpow_natCast]

/-- **Far rows are negligible in every direction.** -/
theorem far_rows {τ : ℝ} (hτ : 0 < τ) : ∃ R : ℝ, 0 < R ∧ ∀ n d : ℕ → ℕ, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop →
    Tendsto (fun k => (datalaw (n k) (d k)).real {X | ∃ v : Ev (d k), ‖v‖ = 1 ∧ τ * n k < ∑ l, above R (X l ⬝ᵥ v.ofLp) ^ 2}) atTop (𝓝 0) := by
  obtain ⟨R, R0, hR⟩ := above_small (show 0 < τ / 4 by positivity)
  refine ⟨R, R0, fun n d hd hn => ?_⟩
  set ζ := min (√τ / 10) (1 / 2) with hz
  have z0 : 0 < ζ := lt_min (by positivity) (by norm_num)
  have z1 : ζ ≤ √τ / 10 := min_le_left _ _
  have lim := (net_zero (c := 1 + 2 / ζ) (b := ζ ^ 2 / 5) (le_add_of_nonneg_right (by positivity)) (by positivity) hd hn).const_mul 2
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => (measureReal_mono fun X hX => ?_).trans ((bulk_all (n := n k) (d := d k) (above_lip R) z0 (min_le_right _ _)).trans_eq ?_)) lim
  · obtain ⟨v, hv, big⟩ := hX
    refine ⟨v, hv, ?_⟩
    have a : √(∫ x, above R x ^ 2 ∂gaussianReal 0 1) ≤ √τ / 2 := by
      rw [show √τ / 2 = √(τ / 4) by rw [Real.sqrt_div' _ (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hR.le
    have b : √(n k) * (√(∫ x, above R x ^ 2 ∂gaussianReal 0 1) + 5 * ζ) ≤ √(n k) * √τ := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    refine b.trans_lt ?_
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_lt' (lt_of_le_of_ne (bulk_nonneg _ _ _) fun e => ?_) |>.mpr ?_
    · have := bulk_sq (above R) X v
      rw [← e, zero_pow two_ne_zero] at this
      rw [← this] at big
      exact absurd big (not_lt.mpr (by positivity))
    · rw [bulk_sq, mul_comm]; exact big
  · rw [mul_assoc]; congr 3; ring
end GaussianCenters
#print axioms GaussianCenters.far_rows
