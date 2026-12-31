import FiveBent
/-! **Four centers**: the differential equation of second order for the slope of the trace curve. -/
open MeasureTheory Set Filter Matrix
open scoped Topology
noncomputable section
namespace GaussianCenters
variable {s : ℝ}

/-- The planar angle function of the neighboring rays, and its value for the cone itself. -/
def side (s : ℝ) : ℝ := arcs (-(s / 3))
def tip : ℝ := arcs (1 / 3)

theorem side_deriv (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt side ((s * side s - 3) / (9 - s ^ 2)) s := by
  have a := (arcs_deriv (z := -(s / 3)) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (((hasDerivAt_id s).div_const 3).neg)
  refine a.congr_deriv ?_
  have q1 : 1 - (-(s / 3)) ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have q2 : 9 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  change ((-(s / 3) * side s + 1) / (1 - (-(s / 3)) ^ 2)) * (-(1 / 3)) = _
  rw [div_mul_eq_mul_div, div_eq_div_iff q1 q2]; ring

/-- The first face term in closed form. -/
def fore (s : ℝ) : ℝ := tip ^ 2 + 9 / 8 * ((1 - s ^ 2) * arcs s ^ 2 - (1 - s ^ 2 / 9) * side s ^ 2)

theorem fore_deriv (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt fore (9 / 4 * arcs s + 3 / 4 * side s) s := by
  have q1 : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have q2 : 9 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have a := ((hasDerivAt_pow 2 s).const_sub 1).mul ((arcs_deriv hs).pow 2)
  have b := (((hasDerivAt_pow 2 s).div_const 9).const_sub 1).mul ((side_deriv hs).pow 2)
  refine (((a.sub b).const_mul (9 / 8)).const_add (tip ^ 2)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp; ring

theorem fore_zero : fore 0 = tip ^ 2 := by simp [fore, side]

theorem same_mass (hs : s ∈ Ioo (-1:ℝ) 1) : (1 - s ^ 2) * mass (sameQ s) = fore s := by
  have d {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun t => (1 - t ^ 2) * mass (sameQ t) - fore t) 0 t := by
    have q1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    refine ((((hasDerivAt_pow 2 t).const_sub 1).mul (sameQ_deriv ht (same_stout ht))).sub (fore_deriv ht)).congr_deriv ?_
    rw [side]; field_simp; ring
  have c := (convex_Ioo (-1:ℝ) 1).is_const_of_fderivWithin_eq_zero (f := fun t => (1 - t ^ 2) * mass (sameQ t) - fore t) (fun t ht => (d ht).differentiableAt.differentiableWithinAt) (fun t ht => by
    rw [fderivWithin_of_isOpen isOpen_Ioo ht]; ext; simp [(d ht).hasFDerivAt.fderiv]) hs (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)
  simp only [same_zero, fore_zero] at c
  rw [tip] at c; linarith

/-- The slope of the trace curve for four centers, up to a factor. -/
def trio (s : ℝ) : ℝ := √(1 - s ^ 2) * (mass (sameQ s) + mass (nextQ s))
/-- The pieces of the right side of the equation. -/
def moon (s : ℝ) : ℝ := 3 / 4 * (21 + s ^ 2) * side s - 6 * s * tip
def moon' (s : ℝ) : ℝ := 3 / 2 * s * side s + 3 / 4 * (21 + s ^ 2) * ((s * side s - 3) / (9 - s ^ 2)) - 6 * tip
def push (s : ℝ) : ℝ := 3 * s * fore s + (1 - s ^ 2) * (27 / 4 * arcs s + moon s / (3 - s ^ 2))
def gust (s : ℝ) : ℝ := 3 * (1 + 2 * s ^ 2) * fore s + (1 - s ^ 2) * (81 / 4 * s * arcs s + 9 / 4 * s * side s + 27 / 4 + s * moon s / (3 - s ^ 2) + (1 - s ^ 2) * (moon' s / (3 - s ^ 2) + 2 * s * moon s / (3 - s ^ 2) ^ 2))

theorem moon_deriv (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt moon (moon' s) s := by
  refine ((((hasDerivAt_pow 2 s).const_add 21).const_mul (3 / 4)).mul (side_deriv hs) |>.sub (((hasDerivAt_id s).const_mul 6).mul_const tip)).congr_deriv ?_
  rw [moon']; push_cast; ring

theorem push_deriv (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun s => push s / √(1 - s ^ 2) ^ 3) (gust s / √(1 - s ^ 2) ^ 5) s := by
  have q : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have D : 3 - s ^ 2 ≠ 0 := by nlinarith
  have c0 := Real.sqrt_pos.mpr q
  have a : HasDerivAt push (3 * fore s + 3 * s * (9 / 4 * arcs s + 3 / 4 * side s) + (-(2 * s) * (27 / 4 * arcs s + moon s / (3 - s ^ 2)) + (1 - s ^ 2) * (27 / 4 * ((s * arcs s + 1) / (1 - s ^ 2)) + (moon' s / (3 - s ^ 2) + 2 * s * moon s / (3 - s ^ 2) ^ 2)))) s := by
    refine ((((hasDerivAt_id s).const_mul 3).mul (fore_deriv hs)).add (((hasDerivAt_pow 2 s).const_sub 1).mul (((arcs_deriv hs).const_mul (27 / 4)).add ((moon_deriv hs).div ((hasDerivAt_pow 2 s).const_sub 3) D)))).congr_deriv ?_
    simp only [id_eq, Pi.add_apply, Pi.div_apply]
    field_simp; push_cast; ring
  refine (a.div ((root_deriv hs).pow 3) (pow_pos c0 3).ne').congr_deriv ?_
  have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt q.le
  simp only [Pi.pow_apply]
  have k (c x y : ℝ) (c0 : 0 < c) : (x * c ^ 3 - y * (((3:ℕ):ℝ) * c ^ (3 - 1) * (-s / c))) / (c ^ 3) ^ 2 = (x * c ^ 2 + 3 * s * y) / c ^ 5 := by
    field_simp; push_cast; ring
  rw [k _ _ _ c0, c2]
  congr 1
  rw [push, gust]
  have q' := q.ne'
  field_simp; ring

theorem trio_deriv (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt trio ((s * trio s + push s / √(1 - s ^ 2) ^ 3) / (4 - s ^ 2)) s := by
  have q : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have D : 3 - s ^ 2 ≠ 0 := by nlinarith
  have T : 4 - s ^ 2 ≠ 0 := by nlinarith
  have c0 := Real.sqrt_pos.mpr q
  refine ((root_deriv hs).mul ((sameQ_deriv hs (same_stout hs)).add (nextQ_deriv hs (next_stout hs)))).congr_deriv ?_
  have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt q.le
  have k (c x y z : ℝ) (c0 : 0 < c) (h : -s * x + c ^ 2 * y = (s * (c ^ 2 * x) + z / c ^ 2) / (4 - s ^ 2)) : -s / c * x + c * y = (s * (c * x) + z / c ^ 3) / (4 - s ^ 2) := by
    have e : -s / c * x + c * y = (-s * x + c ^ 2 * y) / c := by field_simp
    rw [e, h]; field_simp
  refine k _ _ _ _ c0 ?_
  rw [c2, push, moon, ← same_mass hs, show arcs (-(s / 3)) = side s from rfl, show arcs (1 / 3) = tip from rfl]
  have q' := q.ne'
  simp only [Pi.add_apply]
  field_simp; ring

theorem trio_second (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun s => (s * trio s + push s / √(1 - s ^ 2) ^ 3) / (4 - s ^ 2)) ((trio s + 3 * s * ((s * trio s + push s / √(1 - s ^ 2) ^ 3) / (4 - s ^ 2)) + gust s / √(1 - s ^ 2) ^ 5) / (4 - s ^ 2)) s := by
  have T : 4 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  refine ((((hasDerivAt_id s).mul (trio_deriv hs)).add (push_deriv hs)).div ((hasDerivAt_pow 2 s).const_sub 4) T).congr_deriv ?_
  simp only [id_eq, Pi.add_apply, Pi.mul_apply]
  generalize push s / √(1 - s ^ 2) ^ 3 = G
  generalize gust s / √(1 - s ^ 2) ^ 5 = G'
  field_simp; push_cast; ring

/-- The criterion for the second derivative, as an inequality without derivatives. -/
theorem trio_crit {H G G' : ℝ} (T : 0 < 4 - s ^ 2) (h : 3 * G ^ 2 ≤ (8 + s ^ 2) * H ^ 2 + 2 * (4 - s ^ 2) * G' * H) :
    3 * ((s * H + G) / (4 - s ^ 2)) ^ 2 ≤ 2 * H * ((H + 3 * s * ((s * H + G) / (4 - s ^ 2)) + G') / (4 - s ^ 2)) := by
  have e : 2 * H * ((H + 3 * s * ((s * H + G) / (4 - s ^ 2)) + G') / (4 - s ^ 2)) - 3 * ((s * H + G) / (4 - s ^ 2)) ^ 2 = ((8 + s ^ 2) * H ^ 2 + 2 * (4 - s ^ 2) * G' * H - 3 * G ^ 2) / (4 - s ^ 2) ^ 2 := by
    have := T.ne'
    field_simp; ring
  have := div_nonneg (sub_nonneg.mpr h) (sq_nonneg (4 - s ^ 2))
  linarith
end GaussianCenters
#print axioms GaussianCenters.trio_second
