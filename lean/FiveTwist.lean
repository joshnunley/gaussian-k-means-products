import FiveMixed
import FiveIso
import FiveBow
/-! **The prediction matrix under the symmetries of the simplex**, and the bound for a small trace. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {δ : ℝ} {f f' : Ev r → ℝ}

/-- Away from ties the winning vertex follows a symmetry. -/
theorem win_turn (h : Simplex r e) {O : Ev r ≃ₗᵢ[ℝ] Ev r} {π : Equiv.Perm (Fin (r + 1))} (hO : ∀ i, O (e i) = e (π i)) : ∀ᵐ x ∂gau (1 : Mt r), win e (O x) = O (win e x) := by
  filter_upwards [win_unique h] with x hx
  obtain ⟨i, hi, li⟩ := hx
  have lt (j) (hj : j ≠ i) : ⟪e j, x⟫ < ⟪e i, x⟫ := by
    have a : ⟪e j, x⟫ ≤ foil e i (others h i) x := Finset.le_sup' (fun j => ⟪e j, x⟫) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    have : 0 < ⟪e i, x⟫ - foil e i (others h i) x := li
    linarith
  have q (j) : ⟪e j, O x⟫ = ⟪e (π.symm j), x⟫ := by
    have := hO (π.symm j)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, LinearIsometryEquiv.inner_map_map]
  have s (j) (hj : j ≠ π i) : ⟪e j, O x⟫ < ⟪e (π i), O x⟫ := by
    rw [q, q, Equiv.symm_apply_apply]
    exact lt _ fun c => hj (by rw [← c, Equiv.apply_symm_apply])
  have F : First e (π i) (O x) := ⟨fun j => by
    by_cases c : j = π i
    · rw [c]
    · exact (s j c).le, fun j hj => s j hj.ne⟩
  rw [win_first F, win_first hi, hO]

theorem ballot_within (h : Simplex r e) (w : Ev r) : Within ‖w‖ (ballot e w) := ⟨ballot_meas w, ballot_le h w⟩

/-- The agreement only depends on the values almost everywhere. -/
theorem agree_ae (h : Within δ f) (h' : Within δ f') (ae : f =ᵐ[gau (1 : Mt r)] f') {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) : agree f R = agree f' R := by
  have hR := nonneg_iff_posSemidef.mp h0
  have hS := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
  have w : Within (2 * δ) fun x => |f x - f' x| := ⟨(h.meas.sub h'.meas).abs, fun x => by rw [abs_abs]; exact (abs_sub _ _).trans (by linarith [h.le x, h'.le x])⟩
  have z : ∫ x, |f x - f' x| ∂gau (1 : Mt r) = 0 := by
    rw [← integral_zero (Ev r) ℝ (μ := gau (1 : Mt r))]
    refine integral_congr_ae ?_
    filter_upwards [ae] with x hx
    rw [hx, sub_self, abs_zero]
  have s := shift_twice w hR hS 0
  simp only [zero_add, add_sub_cancel] at s
  rw [z] at s
  have v := (integral_eq_zero_iff_of_nonneg (fun x => integral_nonneg fun g => abs_nonneg _) ((w.avg _).int _)).mp s
  refine integral_congr_ae ?_
  filter_upwards [v] with x hx
  have d : (∫ g, f (x + g) ∂gau (1 - R)) - ∫ g, f' (x + g) ∂gau (1 - R) = 0 := by
    rw [← integral_sub ((h.shift x).int _) ((h'.shift x).int _)]
    refine abs_nonpos_iff.mp ((abs_integral_le_integral_abs).trans_eq hx)
  rw [sub_eq_zero.mp d]

/-- The prediction matrix as a quadratic form. -/
theorem forecast_agree (h : Simplex r e) (R : Mt r) (w : Ev r) : quad w (forecast e R) = agree (ballot e w) R := forecast_quad h R w

/-- **The prediction matrix under a symmetry.** -/
theorem forecast_turn (h : Simplex r e) {O : Ev r ≃ₗᵢ[ℝ] Ev r} {π : Equiv.Perm (Fin (r + 1))} (hO : ∀ i, O (e i) = e (π i)) {U : Mt r} (hU : Uᵀ * U = 1) (a : ∀ x, act U x = O x) (b : ∀ x, act Uᵀ x = O.symm x)
    {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) (w : Ev r) : quad w (forecast e (U * R * Uᵀ)) = quad (act Uᵀ w) (forecast e R) := by
  rw [forecast_agree h, forecast_agree h, agree_turn hU (ballot_within h w) h0 h1]
  have n : ‖act Uᵀ w‖ = ‖w‖ := by rw [b, LinearIsometryEquiv.norm_map]
  refine agree_ae (δ := ‖w‖) ⟨(ballot_meas w).comp (act U).continuous.measurable, fun x => ballot_le h w _⟩ (n ▸ ballot_within h (act Uᵀ w)) ?_ h0 h1
  filter_upwards [win_turn h hO] with x hx
  change ⟪w, win e (act U x)⟫ = ⟪act Uᵀ w, win e x⟫
  rw [a, b, hx, ← LinearIsometryEquiv.inner_map_map O.symm, LinearIsometryEquiv.symm_apply_apply]

/-- The trace of the prediction matrix. -/
def clue (e : Fin (r + 1) → Ev r) (R : Mt r) : ℝ := trace (forecast e R)

/-- A unit vector. -/
def axis (i : Fin r) : Ev r := EuclideanSpace.single i 1

theorem axis_norm (i : Fin r) : ‖axis i‖ = 1 := by simp [axis]

theorem trace_axis (M : Mt r) : trace M = ∑ i, quad (axis i) M := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [quad, axis]

theorem clue_agree (h : Simplex r e) (R : Mt r) : clue e R = ∑ i, agree (ballot e (axis i)) R := by
  rw [clue, trace_axis]; exact Finset.sum_congr rfl fun i _ => forecast_agree h R _

theorem clue_nonneg (h : Simplex r e) (R : Mt r) : 0 ≤ clue e R := (forecast_pos h R).trace_nonneg

theorem clue_shift (h : Simplex r e) {R R' D : Mt r} (hR : 0 ≤ R) (hRR : R ≤ R') (hD : 0 ≤ D) (h1 : R' + D ≤ 1) : clue e (R + D) - clue e R ≤ clue e (R' + D) - clue e R' := by
  simp only [clue_agree h, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => agree_shift (ballot_within h _) hR hRR hD h1

theorem clue_turn (h : Simplex r e) {O : Ev r ≃ₗᵢ[ℝ] Ev r} {π : Equiv.Perm (Fin (r + 1))} (hO : ∀ i, O (e i) = e (π i)) {U : Mt r} (hU : Uᵀ * U = 1) (a : ∀ x, act U x = O x) (b : ∀ x, act Uᵀ x = O.symm x)
    {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) : clue e (U * R * Uᵀ) = clue e R := by
  rw [clue, trace_axis]
  simp only [forecast_turn h hO hU a b h0 h1, ← quad_turn]
  rw [← trace_axis, Matrix.trace_mul_cycle, hU, Matrix.one_mul, clue]

/-- **Increments add up at least.** -/
theorem clue_super (h : Simplex r e) {ι : Type*} (S : Finset ι) {D : ι → Mt r} (hD : ∀ i, 0 ≤ D i) {X : Mt r} (hX : 0 ≤ X) (h1 : X + ∑ i ∈ S, D i ≤ 1) :
    ∑ i ∈ S, (clue e (X + D i) - clue e X) ≤ clue e (X + ∑ i ∈ S, D i) - clue e X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [Finset.sum_insert hi] at h1
    have p : 0 ≤ ∑ i ∈ S, D i := Finset.sum_nonneg fun i _ => hD i
    have q : X + (D i + ∑ i ∈ S, D i) = X + ∑ i ∈ S, D i + D i := by abel
    have a := ih (le_trans (by rw [q]; exact le_add_of_nonneg_right (hD i)) h1)
    have b := clue_shift h (R' := X + ∑ i ∈ S, D i) hX (le_add_of_nonneg_right p) (hD i) (by rwa [← q])
    rw [q]; linarith

/-- A turn of the simplex for each permutation. -/
theorem exists_turns (h : Simplex r e) : ∃ U : Equiv.Perm (Fin (r + 1)) → Mt r, ∀ π, (U π)ᵀ * U π = 1 ∧ ∃ O : Ev r ≃ₗᵢ[ℝ] Ev r, (∀ i, O (e i) = e (π i)) ∧ (∀ x, act (U π) x = O x) ∧ ∀ x, act (U π)ᵀ x = O.symm x := by
  choose O hO using h.turn
  choose U hU a b using fun π => exists_matrix (O π)
  exact ⟨U, fun π => ⟨hU π, O π, hO π, a π, b π⟩⟩

/-- **The mean over the symmetries** is a multiple of the identity. -/
theorem turns_sum (h : Simplex r e) {U : Equiv.Perm (Fin (r + 1)) → Mt r} (hU : ∀ π, (U π)ᵀ * U π = 1 ∧ ∃ O : Ev r ≃ₗᵢ[ℝ] Ev r, (∀ i, O (e i) = e (π i)) ∧ (∀ x, act (U π) x = O x) ∧ ∀ x, act (U π)ᵀ x = O.symm x)
    {R : Mt r} (hR : R.IsHermitian) : ∑ π, U π * R * (U π)ᵀ = (Fintype.card (Equiv.Perm (Fin (r + 1))) * trace R / r) • (1 : Mt r) := by
  have r0 : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  set S := ∑ π, U π * R * (U π)ᵀ with hS
  have hermS : S.IsHermitian := by
    rw [hS, IsHermitian, conjTranspose_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, hR.eq]
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_assoc]
  have qs (x : Ev r) : quad x S = ∑ π, quad (act (U π)ᵀ x) R := by
    simp only [← quad_turn]
    rw [hS]; simp only [quad, sum_mulVec, dotProduct_sum]
  have qp (a : Fin (r + 1) × Fin (r + 1)) : quad (pair e a) S = ∑ π : Equiv.Perm (Fin (r + 1)), quad (pair e (π.symm a.1, π.symm a.2)) R := by
    rw [qs]
    refine Finset.sum_congr rfl fun π _ => ?_
    obtain ⟨-, O, hO, -, b⟩ := hU π
    rw [b, pair_back hO]
  have same {a b : Fin (r + 1) × Fin (r + 1)} (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) : quad (pair e a) S = quad (pair e b) S := by
    obtain ⟨σ, h1, h2⟩ := exists_perm ha hb
    rw [qp, qp]
    refine Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun π => ?_
    have t (x) : (Equiv.mulLeft σ⁻¹ π).symm x = π.symm (σ x) := by
      simp [Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
    rw [t, t, h1, h2]
  have r1 : 0 < r := h.pos
  let c := quad (pair e (0, Fin.last r)) S
  have ne : (0 : Fin (r + 1)) ≠ Fin.last r := fun k => by have := congrArg Fin.val k; simp at this; omega
  have d0 : dev e S c = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with k
    · rfl
    · rw [same k (b := (0, Fin.last r)) ne, sub_self, abs_zero]
  have eq : S = c • (1 : Mt r) := by
    obtain ⟨a, b⟩ := matrix_dev h hermS c
    rw [d0, sub_zero] at a; rw [d0, add_zero] at b
    exact le_antisymm b a
  have tr : trace S = Fintype.card (Equiv.Perm (Fin (r + 1))) * trace R := by
    rw [hS, trace_sum, Finset.sum_congr rfl fun π _ => show trace (U π * R * (U π)ᵀ) = trace R by rw [Matrix.trace_mul_cycle, (hU π).1, Matrix.one_mul]]
    simp
  have k : c = Fintype.card (Equiv.Perm (Fin (r + 1))) * trace R / r := by
    rw [← tr, eq, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp
  rw [eq, k]
end GaussianCenters
#print axioms GaussianCenters.turns_sum
