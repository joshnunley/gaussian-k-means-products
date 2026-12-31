import FiveInfer
/-! **The linear part of the winning vertex** is `(a / r) Y`, and the prediction matrix grows at least by `(a / r)²` times the new covariance. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {δ : ℝ} {f : Ev r → ℝ}

/-- The mean product of a coordinate of the winning vertex with a coordinate of the vector. -/
def tilt2 (e : Fin (r + 1) → Ev r) (w θ : Ev r) : ℝ := ∫ y, ballot e w y * ⟪θ, y⟫ ∂gau (1 : Mt r)

theorem tilt2_int (h : Simplex r e) (w θ : Ev r) : Integrable (fun y => ballot e w y * ⟪θ, y⟫) (gau (1 : Mt r)) :=
  (ray_int 1 θ).bdd_mul (c := ‖w‖) (ballot_meas w).aestronglyMeasurable (Eventually.of_forall fun y => ballot_le h w y)

theorem rotate_mean {O : Ev r ≃ₗᵢ[ℝ] Ev r} {g : Ev r → ℝ} (mg : Measurable g) : ∫ x, g (O x) ∂gau (1 : Mt r) = ∫ x, g x ∂gau (1 : Mt r) := by
  obtain ⟨U, hU, a, -⟩ := exists_matrix O
  have k := gau_turn (U := U) (R := 1) PosSemidef.one
  rw [turn_one hU] at k
  have im := integral_map (μ := gau (1 : Mt r)) (act U).continuous.measurable.aemeasurable (f := g) mg.aestronglyMeasurable
  rw [k] at im
  simp only [im, a]

theorem tilt2_turn (h : Simplex r e) (π : Equiv.Perm (Fin (r + 1))) (i j) : tilt2 e (e (π i)) (e (π j)) = tilt2 e (e i) (e j) := by
  obtain ⟨O, hO⟩ := h.turn π
  have mg : Measurable fun y => ballot e (e (π i)) y * ⟪e (π j), y⟫ := (ballot_meas _).mul (by fun_prop)
  rw [tilt2, ← rotate_mean (O := O) mg]
  refine integral_congr_ae ?_
  filter_upwards [win_turn h hO] with x hx
  simp only [ballot]
  rw [hx, ← hO, ← hO, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

theorem ends_ne (hr : 0 < r) : (0 : Fin (r + 1)) ≠ Fin.last r := fun k => by have := congrArg Fin.val k; simp at this; omega

/-- **The linear part of the winning vertex.** -/
theorem tilt2_eq (h : Simplex r e) (w θ : Ev r) : tilt2 e w θ = mean (top e) / r * ⟪w, θ⟫ := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  set β := tilt2 e (e 0) (e 0) with hβ
  set β' := tilt2 e (e 0) (e (Fin.last r)) with hβ'
  have ent (i j) : tilt2 e (e i) (e j) = β' + (β - β') * if i = j then 1 else 0 := by
    split_ifs with k
    · subst k
      have := tilt2_turn h (Equiv.swap 0 i) 0 0
      rw [Equiv.swap_apply_left] at this
      rw [this]; ring
    · obtain ⟨π, p1, p2⟩ := exists_perm k (ends_ne h.pos)
      have := tilt2_turn h π 0 (Fin.last r)
      rw [p1, p2] at this
      rw [this]; ring
  have res (x : Ev r) : x = ((r:ℝ) / (r + 1)) • ∑ i, ⟪e i, x⟫ • e i := by
    rw [h.resolve, smul_smul]
    rw [show (r:ℝ) / (r + 1) * ((r + 1) / r) = 1 by field_simp, one_smul]
  have ip (x y : Ev r) : ∑ i, ⟪e i, x⟫ * ⟪e i, y⟫ = (r + 1) / r * ⟪x, y⟫ := by
    have := congrArg (fun z => ⟪z, y⟫) (h.resolve x)
    simp only [sum_inner, inner_smul_left, conj_trivial] at this
    exact this
  have z (x : Ev r) : ∑ i, ⟪e i, x⟫ = 0 := by rw [← sum_inner, h.sum, inner_zero_left]
  have bil (w θ : Ev r) : tilt2 e w θ = ((r:ℝ) / (r + 1)) ^ 2 * ∑ i, ∑ j, ⟪e i, w⟫ * ⟪e j, θ⟫ * tilt2 e (e i) (e j) := by
    have pt (y : Ev r) : ballot e w y * ⟪θ, y⟫ = ((r:ℝ) / (r + 1)) ^ 2 * ∑ i, ∑ j, ⟪e i, w⟫ * ⟪e j, θ⟫ * (ballot e (e i) y * ⟪e j, y⟫) := by
      have a : ballot e w y = (r:ℝ) / (r + 1) * ∑ i, ⟪e i, w⟫ * ballot e (e i) y := by
        conv_lhs => rw [ballot, res w]
        simp only [inner_smul_left, sum_inner, conj_trivial, ballot]
      have b : ⟪θ, y⟫ = (r:ℝ) / (r + 1) * ∑ i, ⟪e i, θ⟫ * ⟪e i, y⟫ := by
        conv_lhs => rw [res θ]
        simp only [inner_smul_left, sum_inner, conj_trivial]
      rw [a, b, sq, mul_mul_mul_comm, Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [tilt2]
    simp only [pt]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (tilt2_int h _ _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (tilt2_int h _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have form (w θ : Ev r) : tilt2 e w θ = (r:ℝ) / (r + 1) * (β - β') * ⟪w, θ⟫ := by
    rw [bil]
    have s : ∑ i, ∑ j, ⟪e i, w⟫ * ⟪e j, θ⟫ * tilt2 e (e i) (e j) = (β - β') * ((r + 1) / r * ⟪w, θ⟫) := by
      rw [← ip w θ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have t (j) : ⟪e i, w⟫ * ⟪e j, θ⟫ * tilt2 e (e i) (e j) = ⟪e i, w⟫ * β' * ⟪e j, θ⟫ + if i = j then ⟪e i, w⟫ * ⟪e j, θ⟫ * (β - β') else 0 := by
        rw [ent]; split_ifs <;> ring
      simp only [t]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, z, mul_zero, zero_add, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]; ring
    rw [s]; field_simp
  -- the trace
  have tr : ∑ i, tilt2 e (axis i) (axis i) = mean (top e) := by
    simp only [tilt2]
    rw [← integral_finsetSum _ fun i _ => tilt2_int h _ _]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← win_top, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ballot, axis, EuclideanSpace.inner_single_left, mul_comm]
  simp only [form] at tr
  have n (i : Fin r) : ⟪axis i, axis i⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq, axis_norm]; norm_num
  simp only [n, mul_one] at tr
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at tr
  rw [form, ← tr]
  field_simp

/-- The winning vertex has mean zero. -/
theorem ballot_mean (h : Simplex r e) (w : Ev r) : ∫ y, ballot e w y ∂gau (1 : Mt r) = 0 := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have bi (w) : Integrable (ballot e w) (gau (1 : Mt r)) := (ballot_within h w).int _
  have same (i) : ∫ y, ballot e (e i) y ∂gau (1 : Mt r) = ∫ y, ballot e (e 0) y ∂gau (1 : Mt r) := by
    obtain ⟨O, hO⟩ := h.turn (Equiv.swap 0 i)
    rw [← rotate_mean (O := O) (ballot_meas (e i))]
    refine integral_congr_ae ?_
    filter_upwards [win_turn h hO] with x hx
    have : e i = O (e 0) := by rw [hO, Equiv.swap_apply_left]
    simp only [ballot]
    rw [hx, this, LinearIsometryEquiv.inner_map_map]
  have s0 : ∑ i, ∫ y, ballot e (e i) y ∂gau (1 : Mt r) = 0 := by
    rw [← integral_finsetSum _ fun i _ => bi _]
    simp only [ballot, ← sum_inner, h.sum, inner_zero_left, integral_zero]
  simp only [same] at s0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s0
  have z : ∫ y, ballot e (e 0) y ∂gau (1 : Mt r) = 0 := (mul_eq_zero.mp s0).resolve_left (by positivity)
  have a (y) : ballot e w y = (r:ℝ) / (r + 1) * ∑ i, ⟪e i, w⟫ * ballot e (e i) y := by
    have res : w = ((r:ℝ) / (r + 1)) • ∑ i, ⟪e i, w⟫ • e i := by
      rw [h.resolve, smul_smul]
      rw [show (r:ℝ) / (r + 1) * ((r + 1) / r) = 1 by field_simp, one_smul]
    conv_lhs => rw [ballot, res]
    simp only [inner_smul_left, sum_inner, conj_trivial, ballot]
  simp only [a]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => (bi _).const_mul _]
  simp only [integral_const_mul, same, z, mul_zero, Finset.sum_const_zero]

theorem ballot_zero (h : Simplex r e) (w : Ev r) : agree (ballot e w) 0 = 0 := by
  rw [agree, sub_zero, gau_zero, integral_dirac]
  simp only [zero_add]
  rw [ballot_mean h, sq, mul_zero]

theorem forecast_zero (h : Simplex r e) : forecast e 0 = 0 := by
  refine le_antisymm ?_ (nonneg_iff_posSemidef.mpr (forecast_pos h 0))
  refine le_of_quad (forecast_herm 0) isHermitian_zero fun w => ?_
  rw [forecast_agree h, ballot_zero h]; simp [quad]

theorem clue_zero (h : Simplex r e) : clue e 0 = 0 := by rw [clue, forecast_zero h, trace_zero]

/-- **The prediction matrix grows at least linearly.** -/
theorem forecast_rise (h : Simplex r e) {R T : Mt r} (h0 : 0 ≤ R) (hRT : R ≤ T) (h1 : T ≤ 1) : forecast e R + (mean (top e) / r) ^ 2 • (T - R) ≤ forecast e T := by
  have hD : 0 ≤ T - R := sub_nonneg.mpr hRT
  have D1 : T - R ≤ 1 := (sub_le_self _ h0).trans h1
  have herm : ((mean (top e) / r) ^ 2 • (T - R)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, (nonneg_iff_posSemidef.mp hD).1.eq]
  refine le_of_quad ((forecast_herm R).add herm) (forecast_herm T) fun w => ?_
  have sm : quad w ((mean (top e) / r) ^ 2 • (T - R)) = (mean (top e) / r) ^ 2 * quad w (T - R) := by simp [quad, smul_mulVec]
  rw [quad_add, sm, forecast_agree h, forecast_agree h]
  have a := agree_base (ballot_within h w) (R := R) (D := T - R) (nonneg_iff_posSemidef.mp h0) (nonneg_iff_posSemidef.mp hD) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at a
  have b := agree_linear (ballot_within h w) hD D1 w
  have c : ∫ y, ⟪act (T - R) w, y⟫ * ballot e w y ∂gau (1 : Mt r) = mean (top e) / r * quad w (T - R) := by
    rw [quad_act, ← tilt2_eq h, tilt2]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  rw [c] at b
  have q0 := quad_nonneg w hD
  rcases q0.eq_or_lt with q | q
  · rw [← q, mul_zero, add_zero]
    have := (agree_mixed (ballot_within h w) (R := R) (A := T - R) (B := 0) (nonneg_iff_posSemidef.mp h0) (nonneg_iff_posSemidef.mp hD) PosSemidef.zero (by rw [add_sub_cancel, add_zero]; exact h1))
    have pos : 0 ≤ agree (ballot e w) (T - R) := integral_nonneg fun x => sq_nonneg _
    rw [ballot_zero h] at a
    linarith
  · have : (mean (top e) / r) ^ 2 * quad w (T - R) ≤ agree (ballot e w) (T - R) - agree (ballot e w) 0 := by
      refine le_of_mul_le_mul_left ?_ q
      calc _ = (mean (top e) / r * quad w (T - R)) ^ 2 := by ring
        _ ≤ _ := b
    linarith

theorem forecast_mono (h : Simplex r e) {R T : Mt r} (h0 : 0 ≤ R) (hRT : R ≤ T) (h1 : T ≤ 1) : forecast e R ≤ forecast e T :=
  (le_add_of_nonneg_right (smul_nonneg (sq_nonneg _) (sub_nonneg.mpr hRT))).trans (forecast_rise h h0 hRT h1)
end GaussianCenters
#print axioms GaussianCenters.forecast_rise
