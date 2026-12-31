import FiveCap
import FiveSimplex
import PursuitOverlap
import PursuitLarger
/-! **From nearly correct inner products to a nearby optimum.** -/
open MeasureTheory Set Filter Matrix WithLp
open Projection.Law Projection Projection.Teacher
open Projection.Gibbs (St fr)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The sites of a frame: the simplex of radius `a` in the plane of the frame. -/
def sites (a : ℝ) (e : Fin (r + 1) → Ev r) (u : St d (Fin r)) (j : Fin (r + 1)) : Ev d := toLp 2 (a • (fr u *ᵥ (e j).ofLp))

/-- A lower bound of the trace of a root by the matrix itself. -/
theorem trace_root {T : Matrix (Fin r) (Fin r) ℝ} (hT : T.PosSemidef) : (3 * (T * T).trace - ((T * T) * (T * T)).trace) / 2 ≤ T.trace := by
  have s : Tᴴ = T := hT.1
  have m : ((T - 1) * T * (T - 1)).PosSemidef := by
    have := hT.mul_mul_conjTranspose_same (T - 1)
    rwa [conjTranspose_sub, s, conjTranspose_one] at this
  have a := trace_mul_nonneg m hT
  have b := m.trace_nonneg
  have k : (T - 1) * T * (T - 1) * T + (2:ℝ) • ((T - 1) * T * (T - 1)) = (T * T) * (T * T) - (3:ℝ) • (T * T) + (2:ℝ) • T := by
    have e3 : (3:ℝ) • (T * T) = T * T + T * T + T * T := by rw [show (3:ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [e3, two_smul, two_smul]
    noncomm_ring
  have t := congrArg trace k
  rw [trace_add, trace_smul, trace_add, trace_sub, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at t
  linarith

theorem frame_of {Q : Matrix (Fin d) (Fin r) ℝ} (h : Qᵀ * Q = 1) : ∃ u : St d (Fin r), fr u = Q := ⟨Projection.Gibbs.St.mk Q h, rfl⟩

/-- The matrix of a tuple of sites in the coordinates of the simplex. -/
def mix (e : Fin (r + 1) → Ev r) (A : Fin (r + 1) → Ev d) : Matrix (Fin d) (Fin r) ℝ := of fun x b => ∑ j, A j x * e j b

theorem mix_gram (A : Fin (r + 1) → Ev d) (b c : Fin r) : ((mix e A)ᵀ * mix e A) b c = ∑ i, ∑ j, ⟪A i, A j⟫ * (e i b * e j c) := by
  simp only [mul_apply, transpose_apply, mix, of_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp; ring

theorem simplex_gram (h : Simplex r e) (b c : Fin r) : ∑ i, ∑ j, ⟪e i, e j⟫ * (e i b * e j c) = ((r + 1 : ℝ) / r) ^ 2 * (1 : Matrix (Fin r) (Fin r) ℝ) b c := by
  set κ := (r + 1 : ℝ) / r
  have k1 (x : Ev r) (c : Fin r) : ∑ j, ⟪e j, x⟫ * e j c = κ * x c := by
    have := congrArg (fun y : Ev r => y c) (h.resolve x)
    simpa using this
  have a (i) : ∑ j, ⟪e i, e j⟫ * (e i b * e j c) = κ * (e i b * e i c) := by
    have := k1 (e i) c
    calc _ = e i b * ∑ j, ⟪e j, e i⟫ * e j c := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm]; ring
      _ = _ := by rw [this]; ring
  simp only [a]
  rw [← Finset.mul_sum]
  have q := k1 (EuclideanSpace.single b 1) c
  have q' : ∑ j, e j b * e j c = κ * (1 : Matrix (Fin r) (Fin r) ℝ) b c := by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (q.trans ?_)
    · rw [EuclideanSpace.inner_single_right]; simp
    · simp [one_apply, eq_comm]
  rw [q']; ring

/-- The distance to the sites of a frame. -/
theorem sites_dist (h : Simplex r e) (a : ℝ) (A : Fin (r + 1) → Ev d) (u : St d (Fin r)) :
    ∑ j, ‖A j - sites a e u j‖ ^ 2 = ∑ j, ⟪A j, A j⟫ - 2 * a * ((fr u)ᵀ * mix e A).trace + a ^ 2 * (r + 1) := by
  have one (j) : ‖sites a e u j‖ ^ 2 = a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [sites, star_trivial, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have uu : (fr u)ᵀ * fr u = 1 := u.2
    rw [dotProduct_mulVec, vecMul_mulVec, uu, vecMul_one]
    have := h.one j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [this]; ring
  have two : ∑ j, ⟪A j, sites a e u j⟫ = a * ((fr u)ᵀ * mix e A).trace := by
    have l (j) : ⟪A j, sites a e u j⟫ = ∑ b, ∑ x, a * (fr u x b * (A j x * e j b)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_comm]
      simp only [sites, dotProduct, mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [l, trace, diag_apply, mul_apply, transpose_apply, mix, of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
  have ex (j) : ‖A j - sites a e u j‖ ^ 2 = ⟪A j, A j⟫ - 2 * ⟪A j, sites a e u j⟫ + a ^ 2 := by
    rw [norm_sub_sq_real, one, real_inner_self_eq_norm_sq]
  simp only [ex]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, two]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **Nearly correct inner products give a nearby frame.** -/
theorem near_frame (h : Simplex r e) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ d, r ≤ d → ∀ A : Fin (r + 1) → Ev d,
    (∀ i j, |⟪A i, A j⟫ - a ^ 2 * ⟪e i, e j⟫| ≤ δ) → ∃ u : St d (Fin r), ∑ j, ‖A j - sites a e u j‖ ^ 2 ≤ ε := by
  have r0 := h.pos
  have r1 : (0:ℝ) < r := Nat.cast_pos.mpr r0
  set κ := (r + 1 : ℝ) / r with hκ
  have κ1 : 1 ≤ κ := by rw [hκ, le_div_iff₀ r1]; linarith
  set c := a * κ with hc
  have c0 : 0 < c := by positivity
  set k : ℝ := r + 1 with hk
  have k0 : 0 < k := by positivity
  set δ := min (c ^ 2 / k ^ 2) (ε / (k + 2 * r ^ 2 * k ^ 2)) with hδ
  have δ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, δ0, fun d hd A close => ?_⟩
  set H := (mix e A)ᵀ * mix e A with hH
  have pH : H.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (mix e A)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  -- entries of the Gram matrix
  have ent (b c' : Fin r) : |H b c' - c ^ 2 * (1 : Matrix (Fin r) (Fin r) ℝ) b c'| ≤ k ^ 2 * δ := by
    have e1 : H b c' - c ^ 2 * (1 : Matrix (Fin r) (Fin r) ℝ) b c' = ∑ i, ∑ j, (⟪A i, A j⟫ - a ^ 2 * ⟪e i, e j⟫) * (e i b * e j c') := by
      rw [hH, mix_gram, hc, mul_pow, mul_assoc, ← simplex_gram h, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have co (i : Fin (r + 1)) (b : Fin r) : |e i b| ≤ 1 := by
      have := PiLp.norm_apply_le (e i) b
      rwa [h.norm, Real.norm_eq_abs] at this
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)).trans_eq (?_ : ∑ _i : Fin (r + 1), ∑ _j : Fin (r + 1), δ = _))
    · rw [abs_mul, abs_mul]
      exact (mul_le_mul (close i j) (mul_le_one₀ (co i b) (abs_nonneg _) (co j c')) (by positivity) δ0.le).trans_eq (mul_one _)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  -- the polar decomposition
  set S := CFC.sqrt H
  have S0 : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have SS : S * S = H := CFC.sqrt_mul_sqrt_self H (nonneg_iff_posSemidef.mpr pH)
  have St : Sᵀ = S := by have := S0.1; rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨Q, Q1, Q2⟩ := exists_polar hd (S := mix e A) (T := S) (by rw [St, SS])
  obtain ⟨u, hu⟩ := frame_of Q1
  refine ⟨u, ?_⟩
  have tr : ((fr u)ᵀ * mix e A).trace = S.trace := by rw [hu, ← Q2, ← Matrix.mul_assoc, Q1, Matrix.one_mul]
  -- the trace of the root
  let T := c⁻¹ • S
  have T0 : T.PosSemidef := S0.smul (by positivity)
  have TT : T * T = (c ^ 2)⁻¹ • H := by simp only [T, smul_mul_smul_comm, SS]; rw [← mul_inv, sq]
  set D := T * T - 1 with hD
  set η := k ^ 2 * δ / c ^ 2 with hη
  have η0 : 0 ≤ η := by positivity
  have η1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have := mul_le_mul_of_nonneg_left (min_le_left (c ^ 2 / k ^ 2) (ε / (k + 2 * r ^ 2 * k ^ 2))) (sq_nonneg k)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have dent (b c' : Fin r) : |D b c'| ≤ η := by
    have q : D b c' = (H b c' - c ^ 2 * (1 : Matrix (Fin r) (Fin r) ℝ) b c') / c ^ 2 := by
      rw [hD, TT, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; field_simp
    rw [q, abs_div, abs_of_pos (show 0 < c ^ 2 by positivity)]
    exact div_le_div_of_nonneg_right (ent b c') (by positivity)
  have t1 : |D.trace| ≤ r * η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => dent b b).trans_eq ?_)
    simp
  have t2 : (D * D).trace ≤ r ^ 2 * η := by
    simp only [trace, diag_apply, mul_apply]
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c' _ => (le_abs_self _).trans ((abs_mul _ _).trans_le ((mul_le_mul (dent b c') (dent c' b) (abs_nonneg _) η0).trans (mul_le_of_le_one_right η0 η1)))).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have low := trace_root T0
  have e2 : T * T = 1 + D := by rw [hD]; abel
  have e3 : (1 + D) * (1 + D) = 1 + (2:ℝ) • D + D * D := by rw [two_smul]; noncomm_ring
  rw [e2, e3] at low
  simp only [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at low
  have sT : S.trace = c * T.trace := by
    simp only [T, trace_smul, smul_eq_mul]; field_simp
  have low2 : (r:ℝ) - r ^ 2 * η ≤ T.trace := by
    have r2 : (r:ℝ) ≤ r ^ 2 := by have : (1:ℝ) ≤ r := by exact_mod_cast r0
                                  nlinarith
    have := (abs_le.mp t1).1
    have := mul_le_mul_of_nonneg_right r2 η0
    linarith
  have diag : ∑ j, ⟪A j, A j⟫ ≤ k * (a ^ 2 + δ) := by
    refine (Finset.sum_le_sum fun j _ => (?_ : ⟪A j, A j⟫ ≤ a ^ 2 + δ)).trans_eq ?_
    · have := (abs_le.mp (close j j)).2
      rw [h.one, mul_one] at this; linarith
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [sites_dist h, tr, sT]
  have fin : 2 * a * (c * T.trace) ≥ 2 * a * (c * (r - r ^ 2 * η)) := by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low2 c0.le) (by positivity)
  have v1 : a * c * r = a ^ 2 * k := by rw [hc, hκ]; field_simp
  have v2 : a * c * (r ^ 2 * η) ≤ r ^ 2 * k ^ 2 * δ := by
    have : a * c * (r ^ 2 * η) = r ^ 2 * k ^ 2 * δ / κ := by rw [hη, hc]; field_simp
    rw [this]; exact div_le_self (by positivity) κ1
  have v3 : (k + 2 * r ^ 2 * k ^ 2) * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left (min_le_right (c ^ 2 / k ^ 2) (ε / (k + 2 * r ^ 2 * k ^ 2))) (show 0 ≤ k + 2 * r ^ 2 * k ^ 2 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  nlinarith
end GaussianCenters
#print axioms GaussianCenters.near_frame
