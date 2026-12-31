import FiveTwin
import FiveReached
/-! **Two and three centers**: the slope of the trace curve through cone integrals, and the concavity of `h^{-1/2}`. -/
open MeasureTheory Set Filter Matrix
open scoped Topology ENNReal NNReal
open Projection.Law
open Projection.Gibbs (gauss)
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {s : ℝ}

theorem root_deriv (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun s : ℝ => √(1 - s ^ 2)) (-s / √(1 - s ^ 2)) s := by
  have q : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine ((((hasDerivAt_id s).pow 2).const_sub 1).sqrt q.ne').congr_deriv ?_
  have := (Real.sqrt_pos.mpr q).ne'
  simp only [id_eq, Pi.pow_apply]
  field_simp; norm_num

/-- **The slope of the trace curve** from a differential equation for the cone integral. -/
theorem bend_cone (h : Simplex r e) {D : ℝ → ℝ} (hD : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (cone r) ((r * s * cone r s + D s) / (1 - s ^ 2)) s) :
    ∃ κ > 0, ∀ s ∈ Ioo (0:ℝ) 1, ser (up (up (chi e))) s = κ * (√(1 - s ^ 2) ^ r * D s / (1 - s ^ 2)) := by
  obtain ⟨κ, k0, k⟩ := clue_cone h
  refine ⟨κ, k0, fun s hs => ?_⟩
  have hs' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have q : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have c0 := Real.sqrt_pos.mpr q
  have a : HasDerivAt (ser (up (chi e))) (ser (up (up (chi e))) s) s := ser_deriv (Grow.of_summable (chi_curve h).slope) (abs_lt.mpr hs')
  have b : HasDerivAt (fun s => κ * (√(1 - s ^ 2) ^ r * cone r s) - 1 / r) (κ * (√(1 - s ^ 2) ^ r * D s / (1 - s ^ 2))) s := by
    refine (((((root_deriv hs').pow r).mul (hD s hs)).const_mul κ).sub_const (1 / (r:ℝ))).congr_deriv ?_
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.succ_pred_eq_of_pos h.pos).symm⟩
    have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt q.le
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    generalize √(1 - s ^ 2) = c at *
    rw [← c2, pow_succ]; field_simp; ring
  refine a.unique (b.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  rw [← clue_slope h ⟨ht.1.le, ht.2⟩, k t ⟨ht.1.le, ht.2⟩]

theorem recipe_concave (h : Simplex r e) {κ : ℝ} {f f' f'' : ℝ → ℝ} (k : ∀ s ∈ Ioo (0:ℝ) 1, ser (up (up (chi e))) s = κ * f s)
    (d1 : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f (f' s) s) (d2 : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt f' (f'' s) s) (b : ∀ s ∈ Ioo (0:ℝ) 1, 3 * f' s ^ 2 ≤ 2 * f s * f'' s) :
    ConcaveOn ℝ (Ico 0 1) (recipe (chi e)) := by
  have g : Grow (up (up (chi e))) := (Grow.of_summable (chi_curve h).slope).up
  have ab {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : |s| < 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
  refine conc_root (F' := fun s => κ * f' s) (F'' := fun s => κ * f'' s) (fun s hs => (ser_deriv g (ab hs)).continuousAt.continuousWithinAt) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => (d2 s hs).const_mul κ) (fun s hs => ?_)
  · have := ser_mono (up_nonneg (up_nonneg (chi_curve h).nonneg)) g le_rfl hs.1 hs.2
    rw [ser_zero] at this; exact (bend_pos h).trans_le this
  · refine ((d1 s hs).const_mul κ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht using k t ht
  · rw [k s hs]; nlinarith [mul_le_mul_of_nonneg_left (b s hs) (sq_nonneg κ)]

/-- Two centers. -/
theorem concave_one {e : Fin (1 + 1) → Ev 1} (h : Simplex 1 e) : ConcaveOn ℝ (Ico 0 1) (recipe (chi e)) := by
  obtain ⟨κ, _, k⟩ := bend_cone h (D := fun _ => 1) fun s hs => by
    have hs' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    refine ((arcs_deriv hs').congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hs'] with t ht using cone_one ht
    · rw [cone_one hs']; push_cast; ring
  have q {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine recipe_concave h (κ := κ) (f := fun s => (√(1 - s ^ 2))⁻¹) (f' := fun s => s / √(1 - s ^ 2) ^ 3) (f'' := fun s => (1 + 2 * s ^ 2) / √(1 - s ^ 2) ^ 5) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · rw [k s hs]
    have c0 := (Real.sqrt_pos.mpr (q hs)).ne'
    have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (q hs).le
    generalize √(1 - s ^ 2) = c at *
    rw [← c2]; field_simp
  · have c0 := (Real.sqrt_pos.mpr (q hs)).ne'
    refine ((root_deriv ⟨by linarith [hs.1], hs.2⟩).inv c0).congr_deriv ?_
    field_simp
  · have c0 := Real.sqrt_pos.mpr (q hs)
    have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (q hs).le
    refine ((hasDerivAt_id s).div ((root_deriv ⟨by linarith [hs.1], hs.2⟩).pow 3) (pow_pos c0 3).ne').congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]
    have s2 : s ^ 2 = 1 - √(1 - s ^ 2) ^ 2 := by rw [c2]; ring
    generalize √(1 - s ^ 2) = c at *
    field_simp; push_cast; linear_combination c ^ 2 * s2
  · have c0 := Real.sqrt_pos.mpr (q hs)
    generalize √(1 - s ^ 2) = c at *
    rw [div_pow, mul_div_assoc', mul_assoc, ← div_eq_inv_mul, div_div, mul_div_assoc', ← pow_succ, ← pow_mul]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg s]) (by positivity)

theorem arcs_low {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : Real.pi / 2 ≤ arcs z := by
  have z' : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith, h1⟩
  have a := arcs_eq z'
  have b : 0 ≤ Real.arcsin z := Real.arcsin_nonneg.mpr h0
  have c : √(1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  nlinarith [arcs_pos z']

/-- Bounds for the arcsine by its first terms. -/
theorem arcsin_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : x + x ^ 3 / 6 ≤ Real.arcsin x := by
  have m : MonotoneOn (fun x => Real.arcsin x - (x + x ^ 3 / 6)) (Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) ?_ ?_
    · rw [interior_Icc]; intro x hx
      exact ((Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.sub (by fun_prop)).differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      have q : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have c0 := Real.sqrt_pos.mpr q
      have d : HasDerivAt (fun x => Real.arcsin x - (x + x ^ 3 / 6)) (1 / √(1 - x ^ 2) - (1 + x ^ 2 / 2)) x := by
        refine ((Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).sub ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv ?_
        push_cast; ring
      rw [d.deriv, sub_nonneg, le_div_iff₀ c0]
      have c2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt q.le
      refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
      rw [mul_pow, c2]; nlinarith [pow_pos hx.1 4, pow_pos hx.1 6]
  have := m ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [Real.arcsin_zero] at this
  linarith
theorem arcsin_high {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.arcsin x ≤ x + x ^ 3 / 6 + x ^ 5 / 10 := by
  have m : MonotoneOn (fun x => x + x ^ 3 / 6 + x ^ 5 / 10 - Real.arcsin x) (Icc 0 (1/2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) ?_ ?_
    · rw [interior_Icc]; intro x hx
      exact (DifferentiableAt.sub (by fun_prop) (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt).differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      have q : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have c0 := Real.sqrt_pos.mpr q
      have d : HasDerivAt (fun x => x + x ^ 3 / 6 + x ^ 5 / 10 - Real.arcsin x) (1 + x ^ 2 / 2 + x ^ 4 / 2 - 1 / √(1 - x ^ 2)) x := by
        refine ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 5 x).div_const 10)).sub (Real.hasDerivAt_arcsin (by linarith [hx.1]) (by linarith [hx.2]))).congr_deriv ?_
        push_cast; ring
      rw [d.deriv, sub_nonneg, div_le_iff₀ c0]
      have c2 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt q.le
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, c2]
      have y : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
      have y0 : 0 < x ^ 2 := pow_pos hx.1 2
      have e : (1 + x ^ 2 / 2 + x ^ 4 / 2) ^ 2 * (1 - x ^ 2) - 1 ^ 2 = (x ^ 2) ^ 2 / 4 * (1 - 3 * x ^ 2 - (x ^ 2) ^ 2 - (x ^ 2) ^ 3) := by ring
      have f : 0 ≤ (x ^ 2) ^ 2 / 4 * (1 - 3 * x ^ 2 - (x ^ 2) ^ 2 - (x ^ 2) ^ 3) := by
        refine mul_nonneg (by positivity) ?_
        generalize x ^ 2 = y at y y0
        nlinarith [mul_pos y0 y0, mul_nonneg y0.le (sub_nonneg.mpr y), mul_nonneg (mul_pos y0 y0).le (sub_nonneg.mpr y)]
      linarith
  have := m ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [Real.arcsin_zero] at this
  linarith

/-- The criterion for the planar angle function. -/
theorem arcs_bent {z : ℝ} (h0 : -(1/2) ≤ z) (h1 : z < 1) : 3 ≤ (2 + z ^ 2) * arcs z ^ 2 := by
  have p := Real.pi_gt_d4
  rcases le_or_gt 0 z with h | h
  · have := arcs_low h h1
    have a : (1.57:ℝ) ^ 2 ≤ arcs z ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith [sq_nonneg z]
  · have z' : z ∈ Ioo (-1:ℝ) 1 := ⟨by linarith, h1⟩
    have q : 0 < 1 - z ^ 2 := by nlinarith [z'.1, z'.2]
    have a := arcs_eq z'
    obtain ⟨t, rfl⟩ : ∃ t, z = -t := ⟨-z, by ring⟩
    have b := arcsin_high (x := t) (by linarith) (by linarith)
    rw [Real.arcsin_neg] at a
    have t0 : 0 ≤ t := by linarith
    have t1 : t ≤ 1 / 2 := by linarith
    have c : 1.57 - 1.05 * t ≤ √(1 - (-t) ^ 2) * arcs (-t) := by
      have : t + t ^ 3 / 6 + t ^ 5 / 10 ≤ 1.05 * t := by
        have u : t ^ 2 ≤ 1 / 4 := by nlinarith
        nlinarith [mul_nonneg t0 (sub_nonneg.mpr u), mul_nonneg (mul_nonneg t0 (sq_nonneg t)) (sub_nonneg.mpr u)]
      linarith
    have d := pow_le_pow_left₀ (by linarith) c 2
    rw [mul_pow, Real.sq_sqrt q.le] at d
    have f : 3 * (1 - (-t) ^ 2) ≤ (2 + (-t) ^ 2) * (1.57 - 1.05 * t) ^ 2 := by
      nlinarith [mul_nonneg t0 (by linarith : 0 ≤ 1 / 2 - t), mul_nonneg (mul_nonneg t0 t0) (by linarith : 0 ≤ 1 / 2 - t), pow_nonneg t0 3, pow_nonneg t0 4]
    have g : 3 * (1 - (-t) ^ 2) ≤ (1 - (-t) ^ 2) * ((2 + (-t) ^ 2) * arcs (-t) ^ 2) := by nlinarith [sq_nonneg t]
    exact le_of_mul_le_mul_left (by linarith) q

theorem arcs_second {z : ℝ} (h : z ∈ Ioo (-1:ℝ) 1) : HasDerivAt (fun z => (z * arcs z + 1) / (1 - z ^ 2)) (((1 + 2 * z ^ 2) * arcs z + 3 * z) / (1 - z ^ 2) ^ 2) z := by
  have q : 1 - z ^ 2 ≠ 0 := by nlinarith [h.1, h.2]
  refine ((((hasDerivAt_id z).mul (arcs_deriv h)).add_const 1).div ((hasDerivAt_pow 2 z).const_sub 1) q).congr_deriv ?_
  simp only [id_eq, Pi.mul_apply]
  field_simp; ring

theorem arcs_crit {z : ℝ} (h0 : -(1/2) ≤ z) (h1 : z < 1) : 3 * ((z * arcs z + 1) / (1 - z ^ 2)) ^ 2 ≤ 2 * arcs z * (((1 + 2 * z ^ 2) * arcs z + 3 * z) / (1 - z ^ 2) ^ 2) := by
  have b := arcs_bent h0 h1
  rw [div_pow, mul_div_assoc', mul_div_assoc']
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- Three centers. -/
theorem concave_two {e : Fin (2 + 1) → Ev 2} (h : Simplex 2 e) : ConcaveOn ℝ (Ico 0 1) (recipe (chi e)) := by
  obtain ⟨κ, _, k⟩ := bend_cone h (D := fun s => 8 / 3 * arcs s + 4 / 3 * arcs (-(s / 2))) fun s hs => by
    have hs' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    refine ((planeQ_deriv hs' (plane_stout hs')).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hs'] with t ht using cone_two ht
    · rw [cone_two hs']; push_cast; ring
  have q {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have i1 {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have i2 {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : -(s / 2) ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have l (s : ℝ) : HasDerivAt (fun s : ℝ => -(s / 2)) (-(1 / 2)) s := ((hasDerivAt_id s).div_const 2).neg
  refine recipe_concave h (κ := κ) (f := fun s => 8 / 3 * arcs s + 4 / 3 * arcs (-(s / 2)))
    (f' := fun s => 8 / 3 * ((s * arcs s + 1) / (1 - s ^ 2)) + 4 / 3 * ((-(s / 2) * arcs (-(s / 2)) + 1) / (1 - (-(s / 2)) ^ 2) * (-(1 / 2))))
    (f'' := fun s => 8 / 3 * (((1 + 2 * s ^ 2) * arcs s + 3 * s) / (1 - s ^ 2) ^ 2) + 4 / 3 * (((1 + 2 * (-(s / 2)) ^ 2) * arcs (-(s / 2)) + 3 * (-(s / 2))) / (1 - (-(s / 2)) ^ 2) ^ 2 * (-(1 / 2)) * (-(1 / 2))))
    (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_)
  · rw [k s hs, Real.sq_sqrt (q hs).le, mul_div_assoc, mul_div_cancel₀ _ (q hs).ne']
  · exact ((arcs_deriv (i1 hs)).const_mul _).add (((arcs_deriv (i2 hs)).comp s (l s)).const_mul _)
  · exact ((arcs_second (i1 hs)).const_mul _).add ((((arcs_second (i2 hs)).comp s (l s)).mul_const _).const_mul _)
  · refine bent_add (mul_pos (by norm_num) (arcs_pos (i1 hs))) (mul_pos (by norm_num) (arcs_pos (i2 hs))) ?_ ?_
    · have := arcs_crit (z := s) (by linarith [hs.1]) hs.2
      nlinarith
    · have := arcs_crit (z := -(s / 2)) (by linarith [hs.2]) (by linarith [hs.1])
      nlinarith
end GaussianCenters
#print axioms GaussianCenters.concave_one
#print axioms GaussianCenters.concave_two
