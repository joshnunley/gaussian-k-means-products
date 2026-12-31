import FiveFew
import FiveClose
/-! **Explicit lists in blocks.** Their values tend to `√r ∫ √h`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- **At a multiple of the identity** the prediction matrix is a multiple of the identity. -/
theorem forecast_scalar (h : Simplex r e) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : forecast e (s • 1) = (ser (up (chi e)) s / r) • 1 := by
  obtain ⟨U, hU⟩ := exists_turns h
  have P0 : (0 : Mt r) ≤ s • 1 := smul_nonneg hs.1 (nonneg_iff_posSemidef.mpr PosSemidef.one)
  have P1 : s • (1 : Mt r) ≤ 1 := by
    rw [← sub_nonneg, show (1 : Mt r) - s • 1 = (1 - s) • 1 by rw [sub_smul, one_smul]]
    exact smul_nonneg (sub_nonneg.mpr hs.2.le) (nonneg_iff_posSemidef.mpr PosSemidef.one)
  have F := forecast_herm (e := e) (s • (1 : Mt r))
  have N0 : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (r + 1))) := by exact_mod_cast Fintype.card_pos
  have key (w : Ev r) : quad w (forecast e (s • 1)) = clue e (s • 1) / r * ‖w‖ ^ 2 := by
    have one (π) : quad w (U π * forecast e (s • 1) * (U π)ᵀ) = quad w (forecast e (s • 1)) := by
      obtain ⟨u, O, hO, a, b⟩ := hU π
      rw [quad_turn, ← forecast_turn h hO u a b P0 P1]
      congr 2
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_eq_one_comm.mp u]
    have a := congrArg (quad w) (turns_sum h hU F)
    have b : quad w (∑ π, U π * forecast e (s • 1) * (U π)ᵀ) = ∑ π, quad w (U π * forecast e (s • 1) * (U π)ᵀ) := by simp only [quad, sum_mulVec, dotProduct_sum]
    have c (t : ℝ) : quad w (t • (1 : Mt r)) = t * ‖w‖ ^ 2 := by rw [← quad_one w]; simp [quad, smul_mulVec]
    rw [b, Finset.sum_congr rfl fun π _ => one π, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c] at a
    refine mul_left_cancel₀ N0.ne' (a.trans ?_)
    rw [clue]; ring
  have H : ((ser (up (chi e)) s / r) • (1 : Mt r)).IsHermitian := by rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_one]
  have eq (w : Ev r) : quad w (forecast e (s • 1)) = quad w ((ser (up (chi e)) s / r) • (1 : Mt r)) := by
    rw [key, clue_slope h hs, ← quad_one w]; simp [quad, smul_mulVec]
  exact le_antisymm (le_of_quad F H fun w => (eq w).le) (le_of_quad H F fun w => (eq w).ge)

/-- The basis, repeated. -/
def spot (r k : ℕ) : Ev r := toLp 2 fun i => if i.1 = k % r then 1 else 0

theorem spot_norm (hr : 0 < r) (k : ℕ) : ⟪spot r k, spot r k⟫ = 1 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single (⟨k % r, Nat.mod_lt _ hr⟩ : Fin r)]
  · simp [spot]
  · intro i _ hi
    have : i.1 ≠ k % r := fun c => hi (Fin.ext c)
    simp [spot, this]
  · exact fun c => absurd (Finset.mem_univ _) c

theorem spot_total (r a : ℕ) : ∑ x ∈ Finset.range r, vecMulVec (spot r (r * a + x)).ofLp (spot r (r * a + x)).ofLp = (1 : Mt r) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  have t (x) (hx : x ∈ Finset.range r) : vecMulVec (spot r (r * a + x)).ofLp (spot r (r * a + x)).ofLp i j = if i.1 = x then (if i = j then 1 else 0) else 0 := by
    have m : (r * a + x) % r = x := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
    simp only [vecMulVec_apply, spot, m]
    by_cases c : i.1 = x
    · by_cases c' : i = j
      · subst c'; simp [c]
      · have : ¬ j.1 = x := fun q => c' (Fin.ext (c.trans q.symm))
        simp [c, c', this]
    · simp [c]
  rw [Finset.sum_congr rfl t, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr i.2)]

/-- Lists that are constant multiples of the basis in each block. -/
def tiled (r : ℕ) (c : ℕ → ℝ) (k : ℕ) : Ev r := c (k / r) • spot r k

theorem tiled_gram (hr : 0 < r) (c : ℕ → ℝ) (b : ℕ) : gram (tiled r c) (Finset.range (r * b)) = (∑ a ∈ Finset.range b, c a ^ 2) • 1 := by
  induction b with
  | zero => simp [gram]
  | succ b ih =>
    unfold gram at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, add_smul]
    congr 1
    rw [← spot_total r b, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have m : (r * b + x) / r = b := by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt (Finset.mem_range.mp hx), add_zero]
    rw [tiled, m, ofLp_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, sq]

theorem tiled_tale (hr : 0 < r) (c c' : ℕ → ℝ) (b : ℕ) : tale (r * b) (tiled r c) (tiled r c') = r * ∑ a ∈ Finset.range b, c a * c' a := by
  induction b with
  | zero => simp [tale]
  | succ b ih =>
    unfold tale at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_congr rfl fun x hx => show ⟪tiled r c (r * b + x), tiled r c' (r * b + x)⟫ = c b * c' b by
      have m : (r * b + x) / r = b := by rw [Nat.mul_add_div hr, Nat.div_eq_of_lt (Finset.mem_range.mp hx), add_zero]
      rw [tiled, tiled, m, real_inner_smul_left, real_inner_smul_right, spot_norm hr, mul_one]]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

variable {c : ℕ → ℝ}

theorem Curve.slope_mono (h : Curve c) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t < 1) : ser (up c) s ≤ ser (up c) t := ser_mono (up_nonneg h.nonneg) (Grow.of_summable h.slope) h0 hst h1

/-- The predictions in block `a` of a uniform mesh. -/
def stage (c : ℕ → ℝ) (r m a : ℕ) : ℝ := √((ser (up c) (a / m) - ser (up c) ((a - 1 : ℕ) / m)) / r)

theorem stage_sq (h : Curve c) {m a : ℕ} (ha : a < m) : stage c r m a ^ 2 = (ser (up c) (a / m) - ser (up c) ((a - 1 : ℕ) / m)) / r := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  refine Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (h.slope_mono (by positivity) ?_ ?_)) (Nat.cast_nonneg r))
  · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) m0.le
  · rw [div_lt_one m0]; exact_mod_cast ha

theorem stage_sum (h : Curve c) {m b : ℕ} (hb : b < m) : ∑ a ∈ Finset.range (b + 1), stage c r m a ^ 2 = ser (up c) (b / m) / r := by
  induction b with
  | zero => rw [Finset.sum_range_one, stage_sq h hb]; simp [h.slope_zero]
  | succ b ih =>
    rw [Finset.sum_range_succ, ih (by omega), stage_sq h hb, Nat.add_sub_cancel]; ring

/-- **The block list is feasible** without slack. -/
theorem block_feasible (h : Simplex r e) {m : ℕ} (hm : 0 < m) : Feasible e (r * m) 0 (tiled r fun _ => (√m)⁻¹) (tiled r (stage (chi e) r m)) := by
  have cu := chi_curve h
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have g (b : ℕ) : gram (tiled r fun _ => (√(m:ℝ))⁻¹) (Finset.range (r * b)) = ((b:ℝ) / m) • 1 := by
    rw [tiled_gram h.pos, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow, Real.sq_sqrt m0.le]; rfl
  have full : gram (tiled r fun _ => (√(m:ℝ))⁻¹) (Finset.range (r * m)) = 1 := by rw [g, div_self m0.ne', one_smul]
  refine ⟨full, fun j hj => ?_⟩
  set b := j / r with hb
  have b1 : b < m := Nat.div_lt_of_lt_mul hj
  have b2 : r * b ≤ j := Nat.mul_div_le j r
  have b3 : j + 1 ≤ r * (b + 1) := by have := Nat.lt_mul_div_succ j h.pos; exact this
  have s : ((b:ℝ) / m) ∈ Ico (0:ℝ) 1 := ⟨by positivity, by rw [div_lt_one m0]; exact_mod_cast b1⟩
  rw [add_zero]
  calc _ ≤ gram (tiled r (stage (chi e) r m)) (Finset.range (r * (b + 1))) := gram_mono _ b3
    _ = forecast e (gram (tiled r fun _ => (√(m:ℝ))⁻¹) (Finset.range (r * b))) := by rw [tiled_gram h.pos, stage_sum cu b1, g, forecast_scalar h s]
    _ ≤ _ := forecast_mono h (nonneg_iff_posSemidef.mpr (gram_pos _ _)) (gram_mono _ b2) (by rw [← full]; exact gram_mono _ hj.le)

theorem root_int (h : Curve c) : IntervalIntegrable (fun s => √(ser (up (up c)) s)) volume 0 1 := by
  refine ((intervalIntegrable_const (c := (1:ℝ))).add h.bend_int).mono_fun (Real.continuous_sqrt.comp_aestronglyMeasurable h.bend_int.def'.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le zero_le_one] at hs
  have p := h.bend_nonneg hs.1.le
  dsimp only
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith)]
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- The value of the block list is above a partial integral. -/
theorem stage_value (h : Curve c) {m : ℕ} (M : ℕ) (hM : M + 2 ≤ m) :
    ∫ s in (0:ℝ)..(M / m), √(ser (up (up c)) s) ≤ ∑ a ∈ Finset.range (M + 2), √((ser (up c) (a / m) - ser (up c) ((a - 1 : ℕ) / m)) / m) := by
  have m0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  induction M with
  | zero => simp only [Nat.cast_zero, zero_div, intervalIntegral.integral_same]; exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  | succ M ih =>
    have l1 : (((M + 1 : ℕ):ℝ)) / m = (M:ℝ) / m + 1 / m := by push_cast; ring
    have l2 : (((M + 2 : ℕ):ℝ)) / m = ((M + 1 : ℕ):ℝ) / m + 1 / m := by push_cast; ring
    have u : (((M + 2 : ℕ):ℝ)) / m < 1 := by rw [div_lt_one m0]; exact_mod_cast (show M + 2 < m by omega)
    have i1 : (0:ℝ) < 1 / m := by positivity
    have z0 : (0:ℝ) ≤ (M:ℝ) / m := by positivity
    have sub {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) : IntervalIntegrable (fun s => √(ser (up (up c)) s)) volume x y :=
      (root_int h).mono_set (by rw [uIcc_of_le xy, uIcc_of_le zero_le_one]; exact Icc_subset_Icc x0 y1)
    have mono {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y < 1) : ser (up (up c)) x ≤ ser (up (up c)) y := ser_mono (up_nonneg (up_nonneg h.nonneg)) (Grow.of_summable h.slope).up x0 xy y1
    rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (sub le_rfl z0 (by linarith)) (sub z0 (by linarith : (M:ℝ) / m ≤ ((M + 1 : ℕ):ℝ) / m) (by linarith))]
    refine add_le_add (ih (by omega)) ?_
    set y := ((M + 1 : ℕ):ℝ) / m with hy
    have y0 : 0 ≤ y := by positivity
    have a1 : ∫ s in ((M:ℝ) / m)..y, √(ser (up (up c)) s) ≤ √(ser (up (up c)) y) * (1 / m) := by
      have := intervalIntegral.integral_mono_on (by linarith) (sub z0 (by linarith : (M:ℝ) / m ≤ y) (by linarith)) (intervalIntegrable_const (c := √(ser (up (up c)) y))) fun s hs => Real.sqrt_le_sqrt (mono (z0.trans hs.1) hs.2 (by linarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      refine this.trans (le_of_eq ?_)
      rw [l1]; ring
    have a2 : ser (up (up c)) y * (1 / m) ≤ ser (up c) (((M + 2 : ℕ):ℝ) / m) - ser (up c) y := by
      have k := ser_int (up_nonneg h.nonneg) h.slope y0 (show y ≤ ((M + 2 : ℕ):ℝ) / m by linarith) u.le
      rw [← k.2]
      have := intervalIntegral.integral_mono_on (show y ≤ ((M + 2 : ℕ):ℝ) / m by linarith) (intervalIntegrable_const (c := ser (up (up c)) y)) k.1 ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at this
        refine le_trans (le_of_eq ?_) this
        rw [l2]; ring
      · intro s hs
        rcases hs.2.eq_or_lt with q | q
        · exact mono y0 hs.1 (by rw [q]; exact u)
        · exact mono y0 hs.1 (q.trans u)
    refine a1.trans ?_
    rw [show M + 2 - 1 = M + 1 by omega]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (h.bend_nonneg y0), le_div_iff₀ m0]
    refine le_trans (le_of_eq ?_) a2
    field_simp

/-- **The values of the block lists** come close to `√r ∫ √h`. -/
theorem block_lists (h : Simplex r e) {ε : ℝ} (hε : 0 < ε) : ∃ (p : ℕ) (v z : ℕ → Ev r), Feasible e p 0 v z ∧ √r * (∫ s in (0:ℝ)..1, √(ser (up (up (chi e))) s)) - ε < tale p v z := by
  have cu := chi_curve h
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have co := intervalIntegral.continuousOn_primitive_interval (a := (0:ℝ)) (b := 1) (f := fun s => √(ser (up (up (chi e))) s)) (μ := volume) (by
    have := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (root_int cu)
    rwa [uIcc_of_le zero_le_one])
  have sq0 : Tendsto (fun M : ℕ => (M:ℝ) / ((M + 2 : ℕ):ℝ)) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (2:ℝ))
    refine this.congr fun M => by push_cast; rfl
  have lim : Tendsto (fun M : ℕ => √r * ∫ s in (0:ℝ)..((M:ℝ) / ((M + 2 : ℕ):ℝ)), √(ser (up (up (chi e))) s)) atTop (𝓝 (√r * ∫ s in (0:ℝ)..1, √(ser (up (up (chi e))) s))) := by
    refine Tendsto.const_mul _ (((co 1 right_mem_uIcc).tendsto).comp (tendsto_nhdsWithin_iff.mpr ⟨sq0, Eventually.of_forall fun M => ?_⟩))
    rw [uIcc_of_le zero_le_one]
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; push_cast; linarith⟩
  obtain ⟨M, hM⟩ := (lim.eventually_const_lt (sub_lt_self _ hε)).exists
  refine ⟨r * (M + 2), _, _, block_feasible h (show 0 < M + 2 by omega), hM.trans_le ?_⟩
  refine (mul_le_mul_of_nonneg_left (stage_value cu M le_rfl) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [tiled_tale h.pos, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  set x := ser (up (chi e)) (a / ((M + 2 : ℕ):ℝ)) - ser (up (chi e)) ((a - 1 : ℕ) / ((M + 2 : ℕ):ℝ))
  rw [stage, Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_div' _ r0.le]
  have := Real.mul_self_sqrt r0.le
  have := (Real.sqrt_pos.mpr r0).ne'
  field_simp
  rw [Real.sq_sqrt r0.le]

/-- The curve `h^{-1/2}`. -/
def recipe (c : ℕ → ℝ) (s : ℝ) : ℝ := (√(ser (up (up c)) s))⁻¹

theorem recipe_good (h : Curve c) (h0 : 0 < up (up c) 0) (cv : ConcaveOn ℝ (Ico 0 1) (recipe c)) : Good (close (recipe c)) ∧ energy c (close (recipe c)) = ∫ s in (0:ℝ)..1, √(ser (up (up c)) s) := by
  have pos {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : 0 < ser (up (up c)) s := by
    have := ser_mono (up_nonneg (up_nonneg h.nonneg)) (Grow.of_summable h.slope).up le_rfl hs.1 hs.2
    rw [ser_zero] at this; exact h0.trans_le this
  have H : Half (recipe c) := ⟨fun x hx y hy hxy => inv_anti₀ (Real.sqrt_pos.mpr (pos hx)) (Real.sqrt_le_sqrt (ser_mono (up_nonneg (up_nonneg h.nonneg)) (Grow.of_summable h.slope).up hx.1 hxy hy.2)), cv,
    fun s hs => inv_pos.mpr (Real.sqrt_pos.mpr (pos hs))⟩
  have ae {f g : ℝ → ℝ} (k : ∀ s ∈ Ico (0:ℝ) 1, f s = g s) : ∀ᵐ s ∂volume, s ∈ uIoc (0:ℝ) 1 → f s = g s := by
    have : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with s hs m
    rw [uIoc_of_le zero_le_one] at m
    exact k s ⟨m.1.le, lt_of_le_of_ne m.2 hs⟩
  have e1 (s) (hs : s ∈ Ico (0:ℝ) 1) : √(ser (up (up c)) s) = (close (recipe c) s)⁻¹ := by rw [close_eq hs.2, recipe, inv_inv]
  have rc : IntervalIntegrable (fun s => (close (recipe c) s)⁻¹) volume 0 1 := (root_int h).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (ae e1))
  refine ⟨⟨H.adm, rc⟩, ?_⟩
  rw [energy, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (ae fun s hs => ?_)
  rw [close_eq hs.2, recipe, inv_inv]
  have a := Real.mul_self_sqrt (pos hs).le
  have b := (Real.sqrt_pos.mpr (pos hs)).ne'
  nth_rw 1 [← a]
  field_simp; ring

theorem bend_pos (h : Simplex r e) : 0 < up (up (chi e)) 0 := by rw [bend_clues h, clues_first h]; have := brew_pos r 1; positivity

/-- **When `h^{-1/2}` is concave**, lists without slack have values up to the limit. -/
theorem lists_reach (h : Simplex r e) (cv : ConcaveOn ℝ (Ico 0 1) (recipe (chi e))) {ε : ℝ} (hε : 0 < ε) : ∃ (p : ℕ) (v z : ℕ → Ev r), Feasible e p 0 v z ∧ crown e - ε < tale p v z := by
  obtain ⟨p, v, z, f, l⟩ := block_lists h hε
  obtain ⟨g, k⟩ := recipe_good (chi_curve h) (bend_pos h) cv
  refine ⟨p, v, z, f, lt_of_le_of_lt (sub_le_sub_right ?_ ε) l⟩
  rw [crown, ← k]
  exact mul_le_mul_of_nonneg_left (csInf_le (width_bdd (chi_curve h)) ⟨_, g, rfl⟩) (Real.sqrt_nonneg _)
end GaussianCenters
#print axioms GaussianCenters.lists_reach
#print axioms GaussianCenters.block_feasible
#print axioms GaussianCenters.block_lists
