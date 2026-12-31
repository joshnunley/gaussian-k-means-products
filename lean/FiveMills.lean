import FiveFirst
/-! **The ratio of density and distribution function is convex**, and the mean of the tilted law is above a point where the ratio is large. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Law
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

theorem cdf_pos (x : ℝ) : 0 < cdf x := by
  have m : StrictMono cdf := strictMono_of_deriv_pos fun x => by rw [(cdf_deriv x).deriv]; exact bell_pos x
  exact (cdf_nonneg (x - 1)).trans_lt (m (by linarith))

theorem cdf_small {x : ℝ} (hx : x ≤ -1) : cdf x ≤ bell x := by
  have d (y : ℝ) (_ : y ∈ Iic x) : HasDerivAt bell (-(y * bell y)) y := bell_deriv y
  have i : IntegrableOn (fun y => -(y * bell y)) (Iic x) := by
    have := normal_integrable.mp (herm_tempered 1).int
    refine (this.neg.congr (Eventually.of_forall fun y => ?_)).integrableOn
    simp [herm_one, mul_comm]
  have z : Tendsto bell atBot (𝓝 0) := by simpa [herm_zero] using (herm_tempered 0).vanish.2
  have k := integral_Iic_of_hasDerivAt_of_tendsto' d i z
  rw [sub_zero] at k
  rw [← k, cdf]
  refine setIntegral_mono_on bell_int.integrableOn i measurableSet_Iic fun y hy => ?_
  have hy' : y ≤ x := hy
  nlinarith [bell_pos y]

theorem bell_left (n : ℕ) : Tendsto (fun x => x ^ n * bell x) atBot (𝓝 0) := by
  have t : Tempered fun x : ℝ => x ^ n := ⟨(continuous_pow n).aestronglyMeasurable, 1, n, fun x => by
    rw [abs_pow, one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) n⟩
  exact t.vanish.2

theorem cdf_left (n : ℕ) : Tendsto (fun x => x ^ n * cdf x) atBot (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x => ‖x ^ n * bell x‖) ?_ (by simpa using (bell_left n).norm)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Real.norm_of_nonneg (cdf_nonneg x), Real.norm_of_nonneg (bell_pos x).le]
  exact cdf_small hx

theorem from_left {f f' : ℝ → ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, 0 ≤ f' x) (z : Tendsto f atBot (𝓝 0)) (x : ℝ) : 0 ≤ f x :=
  (monotone_of_hasDerivAt_nonneg h h').le_of_tendsto z x

/-- The integrals of the distribution function. -/
def cdf1 (x : ℝ) : ℝ := x * cdf x + bell x
def cdf2 (x : ℝ) : ℝ := ((x ^ 2 + 1) * cdf x + x * bell x) / 2
def cdf3 (x : ℝ) : ℝ := x * cdf2 x + cdf1 x

theorem cdf1_deriv (x : ℝ) : HasDerivAt cdf1 (cdf x) x := (((hasDerivAt_id x).fun_mul (cdf_deriv x)).add (bell_deriv x)).congr_deriv (by simp)
theorem cdf2_deriv (x : ℝ) : HasDerivAt cdf2 (cdf1 x) x :=
  (((((hasDerivAt_pow 2 x).add_const 1).fun_mul (cdf_deriv x)).add ((hasDerivAt_id x).fun_mul (bell_deriv x))).div_const 2).congr_deriv (by simp [cdf1]; ring)
theorem cdf3_deriv (x : ℝ) : HasDerivAt cdf3 (3 * cdf2 x) x := (((hasDerivAt_id x).fun_mul (cdf2_deriv x)).add (cdf1_deriv x)).congr_deriv (by simp [cdf1, cdf2]; ring)

theorem cdf_left0 : Tendsto cdf atBot (𝓝 0) := by simpa using cdf_left 0
theorem bell_left0 : Tendsto bell atBot (𝓝 0) := by simpa using bell_left 0
theorem cdf1_left : Tendsto cdf1 atBot (𝓝 0) := by
  have := (cdf_left 1).add bell_left0
  simp only [add_zero, pow_one] at this; exact this
theorem cdf2_left : Tendsto cdf2 atBot (𝓝 0) := by
  have := (((cdf_left 2).add cdf_left0).add (bell_left 1)).div_const 2
  simp only [add_zero, zero_div] at this
  exact this.congr fun x => by rw [cdf2]; ring
theorem cdf3_left : Tendsto cdf3 atBot (𝓝 0) := by
  have := ((((cdf_left 3).add (cdf_left 1)).add (bell_left 2)).div_const 2).add cdf1_left
  simp only [add_zero, zero_div] at this
  exact this.congr fun x => by rw [cdf3, cdf2]; ring

theorem cdf1_nonneg (x : ℝ) : 0 ≤ cdf1 x := from_left cdf1_deriv cdf_nonneg cdf1_left x
theorem cdf2_nonneg (x : ℝ) : 0 ≤ cdf2 x := from_left cdf2_deriv cdf1_nonneg cdf2_left x
theorem cdf3_nonneg (x : ℝ) : 0 ≤ cdf3 x := from_left cdf3_deriv (fun x => by linarith [cdf2_nonneg x]) cdf3_left x

theorem gap_one (x : ℝ) : 0 ≤ cdf x ^ 2 - cdf1 x * bell x := by
  refine from_left (f := fun x => cdf x ^ 2 - cdf1 x * bell x) (f' := fun x => 2 * (bell x * cdf2 x))
    (fun x => (((cdf_deriv x).fun_pow 2).sub ((cdf1_deriv x).fun_mul (bell_deriv x))).congr_deriv (by simp [cdf1, cdf2]; ring))
    (fun x => by have := mul_nonneg (bell_pos x).le (cdf2_nonneg x); linarith) ?_ x
  simpa using (cdf_left0.pow 2).sub (cdf1_left.mul bell_left0)

theorem gap_two (x : ℝ) : 0 ≤ cdf1 x * cdf x - bell x * cdf2 x := by
  refine from_left (f := fun x => cdf1 x * cdf x - bell x * cdf2 x) (f' := fun x => cdf x ^ 2 + x * bell x * cdf2 x)
    (fun x => (((cdf1_deriv x).fun_mul (cdf_deriv x)).sub ((bell_deriv x).fun_mul (cdf2_deriv x))).congr_deriv (by ring))
    (fun x => ?_) ?_ x
  · have a := mul_nonneg (bell_pos x).le (cdf3_nonneg x)
    rw [cdf3] at a
    nlinarith [gap_one x]
  · simpa using (cdf1_left.mul cdf_left0).sub (bell_left0.mul cdf2_left)

theorem gap_three (x : ℝ) : 0 ≤ cdf1 x ^ 2 + bell x * cdf1 x - cdf x ^ 2 := by
  refine from_left (f := fun x => cdf1 x ^ 2 + bell x * cdf1 x - cdf x ^ 2) (f' := fun x => 2 * (cdf1 x * cdf x - bell x * cdf2 x))
    (fun x => ((((cdf1_deriv x).fun_pow 2).add ((bell_deriv x).fun_mul (cdf1_deriv x))).sub ((cdf_deriv x).fun_pow 2)).congr_deriv (by simp [cdf1, cdf2]; ring))
    (fun x => by linarith [gap_two x]) ?_ x
  simpa using ((cdf1_left.pow 2).add (bell_left0.mul cdf1_left)).sub (cdf_left0.pow 2)

/-- The ratio of the density and the distribution function. -/
def mill (x : ℝ) : ℝ := bell x / cdf x
def mill1 (x : ℝ) : ℝ := -(bell x * cdf1 x) / cdf x ^ 2

theorem mill_deriv (x : ℝ) : HasDerivAt mill (mill1 x) x := by
  have c := (cdf_pos x).ne'
  refine ((bell_deriv x).fun_div (cdf_deriv x) c).congr_deriv ?_
  rw [mill1, cdf1]; ring

theorem mill1_deriv (x : ℝ) : HasDerivAt mill1 (bell x * (cdf1 x ^ 2 + bell x * cdf1 x - cdf x ^ 2) / cdf x ^ 3) x := by
  have c := (cdf_pos x).ne'
  refine ((((bell_deriv x).fun_mul (cdf1_deriv x)).fun_neg).fun_div ((cdf_deriv x).fun_pow 2) (pow_ne_zero 2 c)).congr_deriv ?_
  simp only [cdf1]
  field_simp; ring

theorem mill1_mono : Monotone mill1 := monotone_of_hasDerivAt_nonneg mill1_deriv fun x =>
  div_nonneg (mul_nonneg (bell_pos x).le (gap_three x)) (pow_nonneg (cdf_pos x).le 3)

theorem mill1_nonpos (x : ℝ) : mill1 x ≤ 0 := by
  rw [mill1, neg_div]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (bell_pos x).le (cdf1_nonneg x)) (sq_nonneg _))

/-- The tangent is below the ratio. -/
theorem mill_tangent (u x : ℝ) : mill u + mill1 u * (x - u) ≤ mill x := by
  have cx : ConvexOn ℝ univ mill := Monotone.convexOn_univ_of_deriv (fun x => (mill_deriv x).differentiableAt) (by
    rw [show deriv mill = mill1 from funext fun x => (mill_deriv x).deriv]; exact mill1_mono)
  rcases lt_trichotomy u x with h | rfl | h
  · have := cx.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h (mill_deriv u)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith
  · simp
  · have := cx.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h (mill_deriv u)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith

theorem brew_pos (r p : ℕ) : 0 < brew r p 0 := by
  rw [brew_eq]
  refine (integral_pos_iff_support_of_nonneg (fun x => ?_) (grain_int p (r - p) 0)).mpr ?_
  · simp only [grain, pow_zero, one_mul]; exact (mul_pos (pow_pos (bell_pos x) _) (pow_pos (cdf_pos x) _)).le
  · have : Function.support (grain (p + 1) (r - p) 0) = univ := by
      ext x; simp only [Function.mem_support, mem_univ, iff_true, grain, pow_zero, one_mul]
      exact (mul_pos (pow_pos (bell_pos x) _) (pow_pos (cdf_pos x) _)).ne'
    rw [this]; simp

/-- **The mean of the tilted law** is above every point where the ratio is large. -/
theorem mean_above {r : ℕ} (hr : 2 ≤ r) {u : ℝ} (h : 2 * u ≤ (r - 1) * mill u) : u * brew r 1 0 ≤ brew r 1 1 := by
  have r1 : (0:ℝ) < r - 1 := by have : (2:ℝ) ≤ r := by exact_mod_cast hr
                                linarith
  have c : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have m1 : 2 * brew r 1 1 = (r - 1) * brew r 2 0 := by
    rw [brew_one, c]; push_cast; ring
  have t : mill u * brew r 1 0 + mill1 u * (brew r 1 1 - u * brew r 1 0) ≤ brew r 2 0 := by
    have i0 := grain_int 1 (r - 1) 0
    have i1 := grain_int 1 (r - 1) 1
    have i2 := grain_int 2 (r - 2) 0
    rw [brew_eq, brew_eq, brew_eq]
    have i3 := (i0.const_mul (mill u - mill1 u * u)).add (i1.const_mul (mill1 u))
    have k := integral_mono i3 i2 fun x => by
      have a := mul_le_mul_of_nonneg_right (mill_tangent u x) (mul_pos (pow_pos (bell_pos x) 2) (pow_pos (cdf_pos x) (r - 1))).le
      have b : mill x * (bell x ^ 2 * cdf x ^ (r - 1)) = grain 3 (r - 2) 0 x := by
        have c := (cdf_pos x).ne'
        rw [show r - 1 = r - 2 + 1 by omega, mill, grain]
        field_simp; rw [pow_succ]; ring
      rw [b] at a
      refine le_trans (le_of_eq ?_) a
      simp only [grain, Pi.add_apply]; ring
    simp only [Pi.add_apply] at k
    rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at k
    refine le_trans (le_of_eq ?_) k
    ring
  by_contra k
  push Not at k
  have b0 := brew_pos r 1
  have k1 := mul_nonneg_of_nonpos_of_nonpos (mill1_nonpos u) (sub_nonpos.mpr k.le)
  have k2 : mill u * brew r 1 0 ≤ brew r 2 0 := by linarith
  have k3 := mul_le_mul_of_nonneg_left k2 r1.le
  have k4 := mul_le_mul_of_nonneg_right h b0.le
  nlinarith
end GaussianCenters
#print axioms GaussianCenters.mill_tangent
