import FiveCap
import PursuitGaussConc
/-! **Concentration of the largest score** around its mean, without marks. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ}

/-- The law of a data matrix with standard normal entries. -/
abbrev datalaw (n d : ℕ) : Measure (Fin n → Fin d → ℝ) := Measure.pi fun _ => gauss (Fin d)

/-- A flat vector as a data matrix. -/
def fold (x : EuclideanSpace ℝ (Fin n × Fin d)) : Fin n → Fin d → ℝ := fun i j => x (i, j)

theorem fold_law : (stdGaussian (EuclideanSpace ℝ (Fin n × Fin d))).map fold = datalaw n d := by
  have m : Measurable (fold (n := n) (d := d)) := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
    unfold fold; fun_prop
  rw [← map_pi_eq_stdGaussian, Measure.map_map m (PiLp.continuous_toLp 2 _).measurable]
  have e : (Measure.pi fun _ : Fin n × Fin d => gaussianReal 0 1) = (datalaw n d).map fun X p => X p.1 p.2 := by
    refine (Measure.pi_eq fun s hs => ?_).symm.symm
    have q : Measurable fun (X : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => X p.1 p.2 := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    rw [Measure.map_apply q (MeasurableSet.univ_pi hs)]
    have e : (fun (X : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => X p.1 p.2) ⁻¹' Set.pi univ s = Set.pi univ fun i => Set.pi univ fun j => s (i, j) := by
      ext X; simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rw [e, datalaw, Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [gauss, Measure.pi_pi]
  have q : Measurable fun (X : Fin n → Fin d → ℝ) (p : Fin n × Fin d) => X p.1 p.2 := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  rw [e, Measure.map_map (m.comp (PiLp.continuous_toLp 2 _).measurable) q]
  exact Measure.map_id

theorem fold_norm (x y : EuclideanSpace ℝ (Fin n × Fin d)) : ‖x - y‖ ^ 2 = ∑ i, ‖(toLp 2 (fold x i - fold y i) : Ev d)‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => by rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- A mark without information. -/
abbrev plain (f : (Fin r → ℝ) → ℝ) : Unit → (Fin r → ℝ) → ℝ := fun _ => f

/-- Data with trivial marks. -/
def unmark (X : Fin n → Fin d → ℝ) : Fin n → Unit × (Fin d → ℝ) := fun i => ((), X i)

theorem unmark_law : MeasurePreserving (unmark (n := n) (d := d)) (datalaw n d) (rowlaw (Measure.dirac ()) n d) := by
  refine measurePreserving_pi _ _ fun _ => ⟨measurable_const.prodMk measurable_id, ?_⟩
  rw [Measure.dirac_prod]

/-- The largest score of a data matrix. -/
def best (f : (Fin r → ℝ) → ℝ) (X : Fin n → Fin d → ℝ) : ℝ := peak (plain f) (unmark X)

variable {f : (Fin r → ℝ) → ℝ} {C L : ℝ}

theorem best_near [Nonempty (St d (Fin r))] (h : Loose C (plain f)) (hL : Lip L fun x : Ev r => f x.ofLp) (L0 : 0 ≤ L) (n0 : 0 < n) (d0 : 0 < d) (x y : EuclideanSpace ℝ (Fin n × Fin d)) :
    best f (fold x) ≤ best f (fold y) + L / √d * ‖x - y‖ := by
  refine ciSup_le fun u => ?_
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  refine le_trans ?_ (add_le_add (score_le_peak h (unmark (fold y)) u) le_rfl)
  have one (i : Fin n) : rowval (plain f) (unmark (fold x) i) u ≤ rowval (plain f) (unmark (fold y) i) u + L * ‖(toLp 2 (fold x i - fold y i) : Ev d)‖ := by
    have a := hL (toLp 2 ((fr u)ᵀ *ᵥ fold x i)) (toLp 2 ((fr u)ᵀ *ᵥ fold y i))
    have b := frame_norm u (fold x i - fold y i)
    rw [mulVec_sub, toLp_sub] at b
    exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b L0))
  have s := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at s
  have cs : ∑ i, ‖(toLp 2 (fold x i - fold y i) : Ev d)‖ ≤ √n * ‖x - y‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt n1.le, fold_norm]
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := fun i => ‖(toLp 2 (fold x i - fold y i) : Ev d)‖)
    simpa using this
  have t := mul_le_mul_of_nonneg_left (s.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left cs L0))) (show 0 ≤ (√((n:ℝ) * d))⁻¹ by positivity)
  rw [score, score]
  refine t.trans_eq ?_
  rw [mul_add, Real.sqrt_mul n1.le]
  have p1 := Real.sqrt_pos.mpr n1
  have p2 := Real.sqrt_pos.mpr d1
  congr 1
  field_simp

/-- **Concentration.** -/
theorem best_conc [Nonempty (St d (Fin r))] (h : Loose C (plain f)) (hL : Lip L fun x : Ev r => f x.ofLp) (L0 : 0 ≤ L) (n0 : 0 < n) (d0 : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (datalaw n d).real {X | t ≤ |best f X - ∫ X, best f X ∂datalaw n d|} ≤ 2 * Real.exp (-(t ^ 2 * d / (5 * (L ^ 2 + 1)))) := by
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have K0 : 0 ≤ L / √d := by positivity
  have lip : LipschitzWith (L / √d).toNNReal fun x : EuclideanSpace ℝ (Fin n × Fin d) => best f (fold x) := LipschitzWith.of_le_add_mul _ fun x y => by
    rw [Real.coe_toNNReal _ K0, dist_eq_norm]; exact best_near h hL L0 n0 d0 x y
  have m : Measurable (fold (n := n) (d := d)) := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
    unfold fold; fun_prop
  have mb : Measurable (best (n := n) (d := d) f) := (peak_meas h fun _ => hL).comp unmark_law.measurable
  have c := gaussian_concentration lip
  have v : (((Real.pi ^ 2 / 4).toNNReal * (L / √d).toNNReal ^ 2 : ℝ≥0) : ℝ) ≤ ((5 / 2 * (L ^ 2 + 1) / d).toNNReal : ℝ) := by
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ K0, Real.coe_toNNReal _ (by positivity), div_pow, Real.sq_sqrt d1.le, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ d1.le
    have p : Real.pi ^ 2 / 4 ≤ 5 / 2 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith [sq_nonneg L]
  have s := two_side (mgf_grow c v) ht
  have e : ∫ x, best f (fold x) ∂stdGaussian (EuclideanSpace ℝ (Fin n × Fin d)) = ∫ X, best f X ∂datalaw n d := by
    rw [← fold_law, integral_map m.aemeasurable mb.aestronglyMeasurable]
  rw [e] at s
  rw [← fold_law, map_measureReal_apply m (measurableSet_le measurable_const ((mb.sub_const _).abs)), fold_law]
  refine s.trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  congr 2
  field_simp

section limit
variable {n d : ℕ → ℕ}

/-- **The largest score converges in probability.** -/
theorem best_limit [Nonempty (Fin r)] (hr : 0 < r) (h : Loose C (plain f)) (hL : Lip L fun x : Ev r => f x.ofLp) (L0 : 0 < L) (cen : mean (fun x : Ev r => f x.ofLp) = 0)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {W : ℝ} (hW : Tendsto (fun β : ℝ => cold (fun R => β ^ 2 * agree (fun x : Ev r => f x.ofLp) R) / β) atTop (𝓝 W)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => datalaw (n k) (d k) {X | t ≤ |best f X - W|}) atTop (𝓝 0) := by
  have tot : total (plain f) (Measure.dirac ()) = agree fun x : Ev r => f x.ofLp := by
    funext R; rw [total, integral_dirac]; rfl
  have lim := peak_limit (ν := Measure.dirac ()) hr h (fun _ => hL) L0 (fun _ => cen) hd hn (by rw [tot]; exact hW)
  have e (k : ℕ) : ∫ z, peak (plain f) z ∂rowlaw (Measure.dirac ()) (n k) (d k) = ∫ X, best f X ∂datalaw (n k) (d k) := by
    by_cases ne : Nonempty (St (d k) (Fin r))
    · rw [← unmark_law.map_eq, integral_map unmark_law.measurable.aemeasurable (peak_meas h fun _ => hL).aestronglyMeasurable]; rfl
    · have : IsEmpty (St (d k) (Fin r)) := not_nonempty_iff.mp ne
      simp [best, peak]
  simp only [e] at lim
  have z : Tendsto (fun k => ENNReal.ofReal (2 * Real.exp (-((t / 2) ^ 2 * d k / (5 * (L ^ 2 + 1)))))) atTop (𝓝 0) := by
    have a : Tendsto (fun k => (t / 2) ^ 2 * (d k : ℝ) / (5 * (L ^ 2 + 1))) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop (by positivity)).atTop_div_const (by positivity)
    have b := ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp a).const_mul 2)
    rwa [mul_zero, ENNReal.ofReal_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [(Metric.tendsto_nhds.mp lim) (t / 2) (by positivity), hd.eventually_ge_atTop r, hn.eventually_gt_atTop 0] with k h1 h2 h3
  have ne := state_nonempty h2
  have n0 : 0 < n k := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z] at h3; simp at h3
  have c := best_conc (n := n k) h hL L0.le n0 (hr.trans_le h2) (show 0 ≤ t / 2 by positivity)
  refine le_trans (measure_mono fun X hX => ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr c)
  rw [Real.dist_eq] at h1
  have hX' : t ≤ |best f X - W| := hX
  have := abs_sub_le (best f X) (∫ X, best f X ∂datalaw (n k) (d k)) W
  change t / 2 ≤ _
  linarith
end limit
end GaussianCenters
#print axioms GaussianCenters.best_limit
