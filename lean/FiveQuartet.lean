import FiveRegion
/-! **Two, three and four centers**: `h^{-1/2}` is concave, so a slowly growing number of products attains the best score, and a bounded number does not. -/
open MeasureTheory Set Filter Matrix
open Projection.Law
open scoped Topology
noncomputable section
namespace GaussianCenters
variable {s : ℝ}

theorem trio_zero : trio 0 = 2 * tip ^ 2 := by
  rw [trio, same_zero, next_zero, tip]; norm_num; ring

theorem trio_scale {c P Q H : ℝ} (c0 : 0 < c) (h : 3 * P ^ 2 ≤ (8 + s ^ 2) * (c ^ 2) ^ 3 * H ^ 2 + 2 * (4 - s ^ 2) * Q * (c * H)) :
    3 * (P / c ^ 3) ^ 2 ≤ (8 + s ^ 2) * H ^ 2 + 2 * (4 - s ^ 2) * (Q / c ^ 5) * H := by
  have e : (8 + s ^ 2) * H ^ 2 + 2 * (4 - s ^ 2) * (Q / c ^ 5) * H - 3 * (P / c ^ 3) ^ 2 = ((8 + s ^ 2) * (c ^ 2) ^ 3 * H ^ 2 + 2 * (4 - s ^ 2) * Q * (c * H) - 3 * P ^ 2) / c ^ 6 := by
    field_simp
  have := div_nonneg (sub_nonneg.mpr h) (pow_pos c0 6).le
  linarith

theorem fore_le (hs : s ∈ Ioo (0:ℝ) 1) : fore s ≤ √(1 - s ^ 2) * trio s := by
  have q : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have a := same_mass (s := s) ⟨by linarith [hs.1], hs.2⟩
  have b := mul_nonneg q.le (mass_nonneg (nextQ s))
  rw [trio, ← mul_assoc, Real.mul_self_sqrt q.le, mul_add, a]
  linarith

/-- Four centers. -/
theorem concave_three {e : Fin (3 + 1) → Ev 3} (h : Simplex 3 e) : ConcaveOn ℝ (Ico 0 1) (recipe (chi e)) := by
  obtain ⟨κ, k0, k⟩ := bend_cone h (D := fun s => 9 / 2 * (mass (sameQ s) + mass (nextQ s))) fun s hs => by
    have hs' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
    refine ((hexaQ_deriv hs' (hexa_stout hs')).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hs'] with t ht using cone_three ht
    · rw [cone_three hs']; push_cast; ring
  have q {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have i1 {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
  have k' : ∀ s ∈ Ioo (0:ℝ) 1, ser (up (up (chi e))) s = κ * (9 / 2) * trio s := fun s hs => by
    rw [k s hs, trio]
    have c0 := Real.sqrt_pos.mpr (q hs)
    have c2 : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (q hs).le
    rw [← c2]
    generalize √(1 - s ^ 2) = c at *
    rw [show √(c ^ 2) = c from Real.sqrt_sq c0.le]
    field_simp
  have low {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : 2 * tip ^ 2 ≤ trio s := by
    have co : Tendsto trio (𝓝[>] 0) (𝓝 (trio 0)) := (trio_deriv (s := 0) (by norm_num)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [trio_zero] at co
    refine le_of_tendsto co ?_
    filter_upwards [Ioo_mem_nhdsGT hs.1] with t ht
    have m := ser_mono (up_nonneg (up_nonneg (chi_curve h).nonneg)) (Grow.of_summable (chi_curve h).slope).up ht.1.le ht.2.le hs.2
    rw [k' t ⟨ht.1, ht.2.trans hs.2⟩, k' s hs] at m
    exact le_of_mul_le_mul_left m (by positivity)
  refine recipe_concave h (κ := κ * (9 / 2)) k' (fun s hs => trio_deriv (i1 hs)) (fun s hs => trio_second (i1 hs)) fun s hs => ?_
  refine trio_crit (by nlinarith [hs.1, hs.2]) (trio_scale (Real.sqrt_pos.mpr (q hs)) ?_)
  rw [Real.sq_sqrt (q hs).le]
  rcases le_total s (1 / 2) with g | g
  · exact region_one hs.1.le g (low hs)
  · refine (region_two g hs.2 (fore_le hs)).trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (q hs).le]; ring

/-- **The concavity for two, three and four centers.** -/
theorem recipe_small {r : ℕ} {e : Fin (r + 1) → Ev r} (h : Simplex r e) (hr : r ≤ 3) : ConcaveOn ℝ (Ico 0 1) (recipe (chi e)) := by
  have := h.pos
  interval_cases r
  · exact concave_one h
  · exact concave_two h
  · exact concave_three h
end GaussianCenters
#print axioms GaussianCenters.recipe_small
