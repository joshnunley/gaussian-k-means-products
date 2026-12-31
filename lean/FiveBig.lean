import FivePart
/-! **The limit for potentials with linear growth.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ} {C K L : ℝ} {d : ℕ}

theorem Loose.mild [Nonempty Y] (h : Loose C F) (y : Y) : Mild C (onScores F y) where
  meas := (h.meas.comp measurable_prodMk_left).comp (PiLp.continuous_ofLp 2 _).measurable
  le x := h.le y x.ofLp

/-- The cut and centered potential. -/
def core (T : ℝ) (F : Y → (Fin r → ℝ) → ℝ) (y : Y) (x : Fin r → ℝ) : ℝ := cut T (onScores F y) (toLp 2 x) - mean (cut T (onScores F y))

theorem cut_abs {f : Ev r → ℝ} {T : ℝ} (hT : 0 ≤ T) (x : Ev r) : |cut T f x| ≤ |f x| := by
  rw [cut]
  rcases le_total T (f x) with p | p
  · rw [min_eq_left p, max_eq_right (by linarith), abs_of_nonneg hT]; exact p.trans (le_abs_self _)
  · rw [min_eq_right p]
    rcases le_total (-T) (f x) with p' | p'
    · rw [max_eq_right p']
    · rw [max_eq_left p', abs_neg, abs_of_nonneg hT]; have := neg_abs_le (f x); linarith

/-- The mean norm of a standard Gaussian vector, plus one. -/
def size (r : ℕ) : ℝ := 1 + ∫ x : Ev r, ‖x‖ ∂gau (1 : Matrix (Fin r) (Fin r) ℝ)

theorem size_one : 1 ≤ size r := by have : 0 ≤ ∫ x : Ev r, ‖x‖ ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) := integral_nonneg fun _ => norm_nonneg _
                                    rw [size]; linarith

theorem mean_le_size {C : ℝ} {f : Ev r → ℝ} (h : Mild C f) : |mean f| ≤ C * size r := by
  have m : Integrable (fun g : Ev r => ‖g‖) (gau (1 : Matrix (Fin r) (Fin r) ℝ)) := by simpa using gau_moment (1 : Matrix (Fin r) (Fin r) ℝ) 1
  have i : Integrable (fun g : Ev r => C * (1 + ‖g‖)) (gau (1 : Matrix (Fin r) (Fin r) ℝ)) := ((integrable_const _).add m).const_mul _
  have a : |∫ g, f g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ)| ≤ ∫ g : Ev r, C * (1 + ‖g‖) ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) :=
    norm_integral_le_of_norm_le (f := f) i (Eventually.of_forall h.le)
  rw [integral_const_mul, integral_add (integrable_const _) m] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  exact a

theorem core_joint (mF : Measurable (Function.uncurry F)) (T : ℝ) : Measurable (Function.uncurry (core T F)) := by
  have c : Measurable fun p : Y × Ev r => cut T (onScores F p.1) p.2 := measurable_const.max (measurable_const.min (onScores_meas mF))
  have c1 : Measurable fun p : Y × (Fin r → ℝ) => cut T (onScores F p.1) (toLp 2 p.2) :=
    c.comp (measurable_fst.prodMk ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd))
  have c2 : Measurable fun y : Y => mean (cut T (onScores F y)) := (c.stronglyMeasurable.integral_prod_right (ν := gau (1 : Matrix (Fin r) (Fin r) ℝ))).measurable
  exact c1.sub (c2.comp measurable_fst)

section fixed
variable [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (cen : ∀ y, mean (onScores F y) = 0)
include h

theorem cut_mild' (y : Y) {T : ℝ} (hT : 0 ≤ T) : Mild C (cut T (onScores F y)) where
  meas := measurable_const.max (measurable_const.min (h.mild y).meas)
  le x := (cut_abs hT x).trans ((h.mild y).le x)

theorem core_loose {T : ℝ} (hT : 0 ≤ T) : Loose (2 * C * size r) (core T F) where
  meas := core_joint h.meas T
  le y x := by
    have a := (cut_mild' h y hT).le (toLp 2 x)
    have b := mean_le_size (cut_mild' h y hT)
    have n := norm_nonneg (toLp 2 x : Ev r)
    have s := size_one (r := r)
    have c0 := h.pos
    refine (abs_sub _ _).trans ((add_le_add a b).trans ?_)
    have e1 : C * (1 + ‖(toLp 2 x : Ev r)‖) ≤ C * size r * (1 + ‖(toLp 2 x : Ev r)‖) := by
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right c0 s) (by linarith)
    have e2 : C * size r ≤ C * size r * (1 + ‖(toLp 2 x : Ev r)‖) := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith

include hL in
theorem core_tame {T : ℝ} (hT : 0 ≤ T) (y : Y) : Tame L (2 * T) (onScores (core T F) y) where
  lip x z := by
    have := (cut_tame (hL y) hT).lip x z
    change cut T (onScores F y) x - _ ≤ cut T (onScores F y) z - _ + _
    linarith
  bdd x := by
    have t := cut_tame (hL y) hT
    have m : |mean (cut T (onScores F y))| ≤ T := mean_le t.bdd
    change |cut T (onScores F y) x - mean (cut T (onScores F y))| ≤ _
    exact (abs_sub _ _).trans ((add_le_add (t.bdd x) m).trans_eq (by ring))

theorem core_cen {T : ℝ} (hT : 0 ≤ T) (y : Y) : ∫ g, onScores (core T F) y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  change ∫ g, (cut T (onScores F y) g - mean (cut T (onScores F y))) ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0
  rw [integral_sub ((cut_mild' h y hT).int _) (integrable_const _)]; simp [mean]

/-- The part which is split off. -/
def rest (T : ℝ) (F : Y → (Fin r → ℝ) → ℝ) (y : Y) (x : Fin r → ℝ) : ℝ := F y x - core T F y x

theorem rest_loose {T : ℝ} (hT : 0 ≤ T) : Loose (3 * C * size r) (rest T F) where
  meas := h.meas.sub (core_joint h.meas T)
  le y x := by
    have a := h.le y x
    have b := (core_loose h hT).le y x
    have n := norm_nonneg (toLp 2 x : Ev r)
    have s := size_one (r := r)
    have e1 : C * (1 + ‖(toLp 2 x : Ev r)‖) ≤ C * size r * (1 + ‖(toLp 2 x : Ev r)‖) := by
      refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h.pos s) (by linarith)
    refine (abs_sub _ _).trans ((add_le_add a b).trans ?_)
    linarith

include cen in
theorem rest_cen {T : ℝ} (hT : 0 ≤ T) : ∫ p, rest T F p.1 p.2 ∂ν.prod (gauss (Fin r)) = 0 := by
  rw [integral_prod _ (rest_loose h hT).val_int]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have my : Measurable (rest T F y) := (rest_loose h hT).meas.comp measurable_prodMk_left
  change ∫ x, rest T F y x ∂gauss (Fin r) = 0
  rw [← gau_gauss my]
  change ∫ x : Ev r, (onScores F y x - onScores (core T F) y x) ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0
  rw [integral_sub ((h.mild y).int _) (((core_loose h hT).mild y).int _), core_cen h hT y, sub_zero]
  exact cen y

include cen in
/-- **The split part vanishes** as the cut grows. -/
theorem rest_tail : Tendsto (fun T : ℝ => tail (rest T F) ν) atTop (𝓝 0) := by
  have z : ∫ _p : Y × (Fin r → ℝ), (0:ℝ) ∂ν.prod (gauss (Fin r)) = 0 := integral_zero _ _
  set K := 3 * C * size r
  have dom := ((gauss_exp K 2 r).const_mul (K ^ 2)).comp_snd ν
  rw [← z]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ dom (Eventually.of_forall fun p => ?_)
  · filter_upwards [eventually_ge_atTop 0] with T hT
    have m := (rest_loose h hT).meas
    exact ((m.pow_const 2).mul m.abs.exp).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine Eventually.of_forall fun p => ?_
    have a : |rest T F p.1 p.2| ≤ K * (‖(toLp 2 p.2 : Ev r)‖ + 1) := ((rest_loose h hT).le p.1 p.2).trans_eq (by ring)
    rw [Real.norm_of_nonneg (by positivity), ← sq_abs]
    have b : |rest T F p.1 p.2| ^ 2 ≤ K ^ 2 * (‖(toLp 2 p.2 : Ev r)‖ + 1) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
    exact (mul_le_mul b (Real.exp_le_exp.mpr a) (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  · -- the mean of the cut tends to the mean
    have m := h.mild p.1
    have lim1 : Tendsto (fun T : ℝ => mean (cut T (onScores F p.1))) atTop (𝓝 (mean (onScores F p.1))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => |onScores F p.1 x|) ?_ ?_ (m.int 1).abs (Eventually.of_forall fun x => ?_)
      · filter_upwards [eventually_ge_atTop 0] with T hT; exact (cut_mild' h p.1 hT).meas.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop 0] with T hT; exact Eventually.of_forall fun x => cut_abs hT x
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop |onScores F p.1 x|] with T hT
        have := abs_le.mp hT
        rw [cut, min_eq_right this.2, max_eq_right this.1]
    rw [cen p.1] at lim1
    have lim2 : Tendsto (fun T : ℝ => rest T F p.1 p.2) atTop (𝓝 0) := by
      refine lim1.congr' ?_
      filter_upwards [eventually_ge_atTop |onScores F p.1 (toLp 2 p.2)|] with T hT
      have := abs_le.mp hT
      have e : cut T (onScores F p.1) (toLp 2 p.2) = F p.1 p.2 := by rw [cut, min_eq_right this.2, max_eq_right this.1]; rfl
      rw [rest, core, e]; ring
    have := (lim2.pow 2).mul (Real.continuous_exp.tendsto _ |>.comp lim2.abs)
    simpa using this
end fixed
end GaussianCenters
#print axioms GaussianCenters.rest_tail
