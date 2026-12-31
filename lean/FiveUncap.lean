import FiveTrunc
/-! **The integral formula for Lipschitz functions** with the symmetry of the simplex. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {f : Ev r → ℝ} {L : ℝ}

/-- Lipschitz functions. -/
def Lip (L : ℝ) (f : Ev r → ℝ) : Prop := ∀ x y, f x ≤ f y + L * ‖x - y‖

theorem Lip.abs (h : Lip L f) (x y : Ev r) : |f x - f y| ≤ L * ‖x - y‖ := by
  have a := h x y
  have b := h y x
  rw [norm_sub_rev] at b
  rw [abs_le]; constructor <;> linarith

theorem Lip.cont (h : Lip L f) : Continuous f := by
  have : LipschitzWith (Real.toNNReal |L|) f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (abs_nonneg L)]
    exact (h.abs x y).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _))
  exact this.continuous

theorem Lip.mild (h : Lip L f) : Mild (|f 0| + |L|) f where
  meas := h.cont.measurable
  le x := by
    have a := h.abs x 0
    rw [sub_zero] at a
    have b : |f x| ≤ |f 0| + |f x - f 0| := by have := abs_add_le (f 0) (f x - f 0); rwa [add_sub_cancel] at this
    have c := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg x)
    have d := mul_nonneg (abs_nonneg (f 0)) (norm_nonneg x)
    have := abs_nonneg L
    nlinarith

/-- The mean under the standard law. -/
def mean (f : Ev r → ℝ) : ℝ := ∫ x, f x ∂gau (1 : Mt r)

/-- The function cut at a level. -/
def cut (T : ℝ) (f : Ev r → ℝ) (x : Ev r) : ℝ := max (-T) (min T (f x))

theorem cut_tame (h : Lip L f) {T : ℝ} (hT : 0 ≤ T) : Tame L T (cut T f) where
  lip x y := by
    have a : |cut T f x - cut T f y| ≤ |f x - f y| := (abs_max_sub_max_le_max _ _ _ _).trans (by
      rw [sub_self, abs_zero]
      exact max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans (by rw [sub_self, abs_zero]; exact max_le (abs_nonneg _) le_rfl)))
    have := (le_abs_self _).trans (a.trans (h.abs x y)); linarith
  bdd x := by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem cut_mild (h : Lip L f) {T : ℝ} (hT : 0 ≤ T) : Mild T (cut T f) where
  meas := (cut_tame h hT).continuous.measurable
  le x := ((cut_tame h hT).bdd x).trans (le_mul_of_one_le_right hT (by linarith [norm_nonneg x]))

/-- The square of the part which is cut off. -/
theorem cut_dist (T : ℝ) (hT : 0 ≤ T) (x : Ev r) : (f x - cut T f x) ^ 2 ≤ f x ^ 2 := by
  rw [cut]
  rcases le_total T (f x) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; nlinarith
  · rw [min_eq_right h]
    rcases le_total (-T) (f x) with h' | h'
    · rw [max_eq_right h', sub_self]; simpa using sq_nonneg (f x)
    · rw [max_eq_left h']; nlinarith

theorem cut_lim (h : Lip L f) : Tendsto (fun T : ℝ => ∫ x, (f x - cut T f x) ^ 2 ∂gau (1 : Mt r)) atTop (𝓝 0) := by
  have z : ∫ x : Ev r, (0:ℝ) ∂gau (1 : Mt r) = 0 := integral_zero _ _
  rw [← z]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => f x ^ 2) ?_ ?_ (h.mild.sq_int 1) (Eventually.of_forall fun x => ?_)
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact ((h.mild.meas.sub (cut_mild h hT).meas).pow_const 2).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with T hT
    exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cut_dist T hT x
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |f x|] with T hT
    have := abs_le.mp hT
    rw [cut, min_eq_right this.2, max_eq_right this.1, sub_self]; simp

theorem sq_mean {C : ℝ} {g : Ev r → ℝ} (h : Mild C g) : (∫ x, g x ∂gau (1 : Mt r)) ^ 2 ≤ ∫ x, g x ^ 2 ∂gau (1 : Mt r) := by
  have q : 0 ≤ ∫ x, (g x - ∫ y, g y ∂gau (1 : Mt r)) ^ 2 ∂gau (1 : Mt r) := integral_nonneg fun _ => sq_nonneg _
  set m := ∫ y, g y ∂gau (1 : Mt r)
  have e (x : Ev r) : (g x - m) ^ 2 = g x ^ 2 - 2 * m * g x + m ^ 2 := by ring
  simp only [e] at q
  have i3 : Integrable (fun x => g x ^ 2 - 2 * m * g x) (gau (1 : Mt r)) := (h.sq_int _).sub ((h.int _).const_mul _)
  rw [integral_add i3 (integrable_const _), integral_sub (h.sq_int _) ((h.int _).const_mul _), integral_const_mul] at q
  simp only [integral_const, probReal_univ, one_smul] at q
  change 0 ≤ (∫ x, g x ^ 2 ∂gau (1 : Mt r)) - 2 * m * m + m ^ 2 at q
  linarith

/-- The agreement of the centered function. -/
def center (f : Ev r → ℝ) (R : Mt r) : ℝ := agree (fun x => f x - mean f) R

/-- **Centered cuts give nearly the same agreement.** -/
theorem cut_near (h : Lip L f) {ε : ℝ} (hε : 0 < ε) : ∃ T, 0 ≤ T ∧ Cap (fun R => center f R - center (cut T f) R) ε := by
  set V := ∫ x, f x ^ 2 ∂gau (1 : Mt r) with hV
  have V0 : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  set t := (8 * V + 1) / ε with ht
  have t0 : 0 < t := by positivity
  have lim := (cut_lim h).eventually (gt_mem_nhds (show 0 < ε / (4 * t) by positivity))
  obtain ⟨T, hT, T0⟩ := (lim.and (eventually_ge_atTop 0)).exists
  refine ⟨T, T0, fun R h0 h1 => ?_⟩
  have m := cut_mild h T0
  have one : Mild 1 (fun _ : Ev r => (1:ℝ)) := ⟨measurable_const, fun x => by have := norm_nonneg x; simp⟩
  have mc {C : ℝ} {g : Ev r → ℝ} (hg : Mild C g) (a : ℝ) : Mild (C + |a|) fun x => g x - a := ⟨hg.meas.sub_const a, fun x => by
    have n := norm_nonneg x
    refine (abs_sub _ _).trans ((add_le_add (hg.le x) (le_mul_of_one_le_right (abs_nonneg a) (by linarith : 1 ≤ 1 + ‖x‖))).trans_eq (by ring))⟩
  have a := agree_close (mc h.mild (mean f)) (mc m (mean (cut T f))) h0 h1 t0
  -- a centered function has a smaller second moment
  have var {C : ℝ} {g : Ev r → ℝ} (hg : Mild C g) : ∫ x, (g x - mean g) ^ 2 ∂gau (1 : Mt r) ≤ ∫ x, g x ^ 2 ∂gau (1 : Mt r) := by
    have e (x : Ev r) : (g x - mean g) ^ 2 = g x ^ 2 - 2 * mean g * g x + mean g ^ 2 := by ring
    simp only [e]
    have i3 : Integrable (fun x => g x ^ 2 - 2 * mean g * g x) (gau (1 : Mt r)) := (hg.sq_int _).sub ((hg.int _).const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub (hg.sq_int _) ((hg.int _).const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    change (∫ x, g x ^ 2 ∂gau (1 : Mt r)) - 2 * mean g * mean g + mean g ^ 2 ≤ _
    nlinarith [sq_nonneg (mean g)]
  have e1 : ∫ x, (f x - mean f - (cut T f x - mean (cut T f))) ^ 2 ∂gau (1 : Mt r) ≤ ε / (4 * t) := by
    have w := var (h.mild.sub m)
    have : mean (fun x => f x - cut T f x) = mean f - mean (cut T f) := integral_sub (h.mild.int _) (m.int _)
    rw [this] at w
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) (w.trans hT.le)
    simp only; ring
  have e2 : ∫ x, (f x - mean f + (cut T f x - mean (cut T f))) ^ 2 ∂gau (1 : Mt r) ≤ 4 * V := by
    have w := var (h.mild.add m)
    have : mean (fun x => f x + cut T f x) = mean f + mean (cut T f) := integral_add (h.mild.int _) (m.int _)
    rw [this] at w
    have k : ∫ x, (f x + cut T f x) ^ 2 ∂gau (1 : Mt r) ≤ ∫ x, 4 * f x ^ 2 ∂gau (1 : Mt r) := by
      refine integral_mono ((h.mild.add m).sq_int _) ((h.mild.sq_int _).const_mul 4) fun x => ?_
      have b : |cut T f x| ≤ |f x| := by
        rw [cut]
        rcases le_total T (f x) with p | p
        · rw [min_eq_left p, max_eq_right (by linarith), abs_of_nonneg T0]; exact p.trans (le_abs_self _)
        · rw [min_eq_right p]
          rcases le_total (-T) (f x) with p' | p'
          · rw [max_eq_right p']
          · rw [max_eq_left p', abs_neg, abs_of_nonneg T0]; have := neg_abs_le (f x); linarith
      have b2 : |f x + cut T f x| ≤ 2 * |f x| := (abs_add_le _ _).trans (by linarith)
      have := sq_le_sq' (by have := abs_nonneg (f x + cut T f x); have := abs_nonneg (f x); linarith) b2
      rw [sq_abs, mul_pow, sq_abs] at this
      simp only; linarith
    rw [integral_const_mul] at k
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) (w.trans k)
    simp only; ring
  refine a.trans ?_
  have g1 : t / 2 * (ε / (4 * t)) = ε / 8 := by field_simp; norm_num
  have g2 : t⁻¹ / 2 * (4 * V) ≤ ε / 4 := by
    rw [ht, inv_div, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have k1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ t / 2 by positivity)
  have k2 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ t⁻¹ / 2 by positivity)
  rw [g1] at k1
  linarith
end GaussianCenters
#print axioms GaussianCenters.cut_near
