import FiveCrowd
import FiveTails
/-! **The rows of a frame found by a procedure**: fresh columns, a shift along the list, and a small remainder. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm Frame0 stair rate)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

theorem row_coords (x : Fin n → Ev r) : ∑ l, ‖x l‖ ^ 2 = ∑ i, ∑ l, x l i ^ 2 := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => EuclideanSpace.real_norm_sq_eq _

theorem sum_coord (K : Finset ℕ) (c : ℕ → ℝ) (v : ℕ → Ev r) (i : Fin r) : (∑ k ∈ K, c k • v k) i = ∑ k ∈ K, c k * v k i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl

/-- Combinations of orthogonal directions. -/
theorem fold_sq {B : ℕ → Fin n → ℝ} (hB : Frame0 B) (N : ℕ) (c : ℕ → ℝ) (v : ℕ → Ev r) {M : ℝ} (hc : ∀ k < N, B k ≠ 0 → c k ^ 2 ≤ M) (hM : 0 ≤ M) :
    ∑ l, ‖∑ k ∈ Finset.range N, (c k * B k l) • v k‖ ^ 2 ≤ M * ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos N with z | p
  · subst z; simp
  let c' : ℕ → ℝ := fun k => if B k = 0 then 0 else c k
  have e1 (k l) : c k * B k l = c' k * B k l := by
    by_cases h : B k = 0
    · simp [h]
    · simp [c', h]
  have b (k) (hk : k < N) : c' k ^ 2 ≤ M := by
    by_cases h : B k = 0
    · simpa [c', h] using hM
    · simpa [c', h] using hc k hk h
  rw [row_coords, Finset.mul_sum]
  have s (i : Fin r) : ∑ l, (∑ k ∈ Finset.range N, (c k * B k l) • v k) i ^ 2 ≤ ∑ k ∈ Finset.range N, (c' k * v k i) ^ 2 := by
    have := blend_sq hB (show N - 1 < N by omega) fun k => c' k * v k i
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) this
    rw [sum_coord]
    unfold blend
    rw [show N - 1 + 1 = N by omega]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [e1]; ring
  refine (Finset.sum_le_sum fun i _ => s i).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (b k (Finset.mem_range.mp hk)) (sq_nonneg _)

variable (q : ℕ → Expose.Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

/-- The rows of the data in a frame with coefficients `v`. -/
def rows (N : ℕ) (v : ℕ → Ev r) (l : Fin n) : Ev r := ∑ k ∈ Finset.range N, Expose.img q ξ k l • v k

/-- The remainder. -/
def stray (N : ℕ) (v : ℕ → Ev r) (l : Fin n) : Ev r :=
  ∑ k ∈ Finset.range N, ((Expose.len q ξ k - √d) * Expose.lft q ξ k l) • v k - ∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i) l • v k

theorem rows_eq {N : ℕ} {v : ℕ → Ev r} (hz : ∀ k, Expose.rgt q ξ k = 0 → v k = 0) (l : Fin n) :
    rows q ξ N v l = tally v (Finset.range N) ξ l + (√d • ∑ k ∈ Finset.range N, Expose.lft q ξ k l • v k + stray q ξ N v l) := by
  unfold rows stray tally
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Expose.rgt_unit q ξ k with z | z
  · rw [hz k z]; simp
  · rw [Expose.img_eq, z, one_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    module

theorem stray_sq {N : ℕ} {v : ℕ → Ev r} (hv : gram v (Finset.range N) = 1) {τ s : ℝ} (g1 : ∀ k < N, Expose.lft q ξ k ≠ 0 → |Expose.len q ξ k - √d| ≤ τ * √d)
    (g2 : ∀ a : ℕ → ℝ, stair (Expose.lft q ξ) (fun k => (ξ k).2) N a ⬝ᵥ stair (Expose.lft q ξ) (fun k => (ξ k).2) N a ≤ s * n * ∑ k ∈ Finset.range N, a k ^ 2) :
    ∑ l, ‖stray q ξ N v l‖ ^ 2 ≤ 2 * (τ ^ 2 * d * r + s * n * r) := by
  have tr : ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 = r := by rw [← gram_trace, hv]; simp
  have a := fold_sq (Expose.frame_lft q ξ) N (fun k => Expose.len q ξ k - √d) v (M := τ ^ 2 * d) (fun k hk h => by
    have := pow_le_pow_left₀ (abs_nonneg _) (g1 k hk h) 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at this) (by positivity)
  rw [tr] at a
  have b : ∑ l, ‖∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i) l • v k‖ ^ 2 ≤ s * n * r := by
    rw [row_coords, ← tr]
    have c (i : Fin r) : ∑ l, (∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i) l • v k) i ^ 2 ≤ s * n * ∑ k ∈ Finset.range N, v k i ^ 2 := by
      refine le_trans (le_of_eq ?_) (g2 fun k => v k i)
      change _ = ∑ l, stair (Expose.lft q ξ) (fun k => (ξ k).2) N (fun k => v k i) l * stair (Expose.lft q ξ) (fun k => (ξ k).2) N (fun k => v k i) l
      refine Finset.sum_congr rfl fun l _ => ?_
      have : stair (Expose.lft q ξ) (fun k => (ξ k).2) N (fun k => v k i) l = (∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i) l • v k) i := by
        rw [sum_coord]
        unfold stair
        rw [Finset.sum_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [this, sq]
    refine (Finset.sum_le_sum fun i _ => c i).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ => (EuclideanSpace.real_norm_sq_eq _).symm
  have p (l) : ‖stray q ξ N v l‖ ^ 2 ≤ 2 * ‖∑ k ∈ Finset.range N, ((Expose.len q ξ k - √d) * Expose.lft q ξ k l) • v k‖ ^ 2 + 2 * ‖∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i) l • v k‖ ^ 2 := by
    unfold stray
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (∑ k ∈ Finset.range N, ((Expose.len q ξ k - √d) * Expose.lft q ξ k l) • v k) (∑ k ∈ Finset.range N, (∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i) l • v k)) 2
    exact this.trans (add_sq_le.trans_eq (by ring))
  refine (Finset.sum_le_sum fun l _ => p l).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

theorem shift_sq {N : ℕ} {v : ℕ → Ev r} (hv : gram v (Finset.range N) = 1) :
    ∑ l, ‖√d • ∑ k ∈ Finset.range N, Expose.lft q ξ k l • v k‖ ^ 2 ≤ d * r := by
  have tr : ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 = r := by rw [← gram_trace, hv]; simp
  have a := fold_sq (Expose.frame_lft q ξ) N (fun _ => √d) v (M := d) (fun k _ _ => (Real.sq_sqrt (Nat.cast_nonneg d)).le) (Nat.cast_nonneg d)
  rw [tr] at a
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) a
  rw [Finset.smul_sum]
  simp only [smul_smul]

/-- The whole move of the rows. -/
theorem move_sq {N : ℕ} {v : ℕ → Ev r} (hv : gram v (Finset.range N) = 1) {κ : ℝ} (hs : ∑ l, ‖stray q ξ N v l‖ ^ 2 ≤ d * κ ^ 2) :
    ∑ l, ‖√d • ∑ k ∈ Finset.range N, Expose.lft q ξ k l • v k + stray q ξ N v l‖ ^ 2 ≤ d * (2 * r + 2 * κ ^ 2) := by
  have a := shift_sq q ξ hv
  have p (l) : ‖√d • ∑ k ∈ Finset.range N, Expose.lft q ξ k l • v k + stray q ξ N v l‖ ^ 2 ≤ 2 * ‖√d • ∑ k ∈ Finset.range N, Expose.lft q ξ k l • v k‖ ^ 2 + 2 * ‖stray q ξ N v l‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (add_sq_le.trans_eq (by ring))
  refine (Finset.sum_le_sum fun l _ => p l).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith
end GaussianCenters
#print axioms GaussianCenters.move_sq
