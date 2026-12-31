import FiveDrill
import FiveTag
/-! **The marked score of the plan** is the value of the list which it follows, up to small errors. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise nrm stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r p : ℕ} {e : Fin (r + 1) → Ev r}

/-- Combinations of columns. -/
theorem fold_mag (I : Finset ℕ) (a : ℕ → Fin n → ℝ) (v : ℕ → Ev r) : ∑ l, ‖∑ k ∈ I, a k l • v k‖ ^ 2 ≤ (∑ k ∈ I, mag (a k) * ‖v k‖) ^ 2 := by
  let g : ℕ → PiLp 2 fun _ : Fin n => Ev r := fun k => toLp 2 fun l => a k l • v k
  have e1 (k) : ‖g k‖ = mag (a k) * ‖v k‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (mul_nonneg (mag_nonneg _) (norm_nonneg _)) two_ne_zero, PiLp.norm_sq_eq_of_L2, mul_pow, mag_sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    change ‖a k l • v k‖ ^ 2 = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have e2 : ‖∑ k ∈ I, g k‖ ^ 2 = ∑ l, ‖∑ k ∈ I, a k l • v k‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [← e2]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => e1 k)) 2

theorem dot_scaled {x a : Fin n → ℝ} {s M : ℝ} (n0 : 0 < n) (hx : mag x ≤ s) (ha : mag a ≤ √(n:ℝ) * M) (s0 : 0 ≤ s) : |(√(n:ℝ))⁻¹ * (x ⬝ᵥ a)| ≤ s * M := by
  have n1 : (0:ℝ) < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr n0)
  rw [abs_mul, abs_of_pos (inv_pos.mpr n1), inv_mul_le_iff₀ n1]
  exact (dot_mag x a).trans ((mul_le_mul hx ha (mag_nonneg _) s0).trans_eq (by ring))

/-- **The score of the plan.** -/
theorem perform (h : Simplex r e) (n0 : 0 < n) (d0 : 0 < d) {N : ℕ} (hN : p ≤ N) {v z : ℕ → Ev r} (vz : ∀ k, p ≤ k → v k = 0) {q : ℕ → Expose.Query (Fin n) (Fin d)} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {W : Fin n → Ev r} {u : ℕ → Fin n → ℝ}
    {s₀ α β τ κ θ η : ℝ} (α0 : 0 ≤ α) (α1 : α ≤ 1) (τ0 : 0 ≤ τ) (κ0 : 0 ≤ κ) (β0 : 0 ≤ β) (θ0 : 0 ≤ θ) (hW : ∀ l, ‖W l‖ ≤ β)
    (F : |(√((n:ℝ) * d))⁻¹ * ∑ l, (top e (rows q ξ N v l) - mean (top e)) - tale N v (tie e (Expose.lft q ξ) (rows q ξ N v))| ≤ s₀)
    (g0 : ∀ k < p, Expose.rgt q ξ k ≠ 0 ∧ Expose.lft q ξ k ≠ 0 ∧ mag (Expose.lft q ξ k - u k) ≤ α)
    (g1 : ∀ k < p, |Expose.len q ξ k - √d| ≤ τ * √d) (g2 : ∀ k < p, mag (comb q ξ k) ≤ κ * √d)
    (g3 : ∑ l, ‖win e (rows q ξ N v l) - win e (tally v (Finset.range N) ξ l)‖ ^ 2 ≤ n * θ ^ 2)
    (g4 : ∀ k < p, |(√((n:ℝ) * d))⁻¹ * ((ξ k).2 ⬝ᵥ fun l => ⟪v k, W l⟫)| ≤ η)
    (g5 : ∀ k < p, |(√(n:ℝ))⁻¹ * (u k ⬝ᵥ fun l => ⟪v k, win e (tally v (Finset.range N) ξ l)⟫ + ⟪v k, W l⟫) - ⟪v k, z k⟫| ≤ η) :
    |(√((n:ℝ) * d))⁻¹ * ∑ l, (top e (rows q ξ N v l) + ⟪W l, rows q ξ N v l⟫ - mean (top e)) - tale p v z| ≤ s₀ + ∑ k ∈ Finset.range p, ((α + 2 * θ + (τ + α + κ) * β) * ‖v k‖ + 2 * η) := by
  have n1 : (0:ℝ) < √(n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr n0)
  have d1 : (0:ℝ) < √(d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr d0)
  have n2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  set y := rows q ξ N v with hy
  set t := tally v (Finset.range N) ξ with ht
  set A : ℕ → Fin n → ℝ := fun k l => ⟪v k, W l⟫ with hA
  set X : ℕ → Fin n → ℝ := fun k l => ⟪v k, win e (y l)⟫ with hX
  set X' : ℕ → Fin n → ℝ := fun k l => ⟪v k, win e (t l)⟫ with hX'
  have cs (k) (c : Fin n → Ev r) {M : ℝ} (M0 : 0 ≤ M) (hc : ∑ l, ‖c l‖ ^ 2 ≤ n * M ^ 2) : mag (fun l => ⟪v k, c l⟫) ≤ √(n:ℝ) * (M * ‖v k‖) := by
    refine mag_le (by positivity) ?_
    calc ∑ l, ⟪v k, c l⟫ ^ 2 ≤ ∑ l, ‖v k‖ ^ 2 * ‖c l‖ ^ 2 := Finset.sum_le_sum fun l _ => by
          rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ ≤ ‖v k‖ ^ 2 * (n * M ^ 2) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = (√(n:ℝ) * (M * ‖v k‖)) ^ 2 := by rw [mul_pow, n2]; ring
  have mA (k) : mag (A k) ≤ √(n:ℝ) * (β * ‖v k‖) := cs k W β0 ((Finset.sum_le_sum fun l _ => pow_le_pow_left₀ (norm_nonneg _) (hW l) 2).trans_eq (by simp))
  have mX (k) : mag (X k) ≤ √(n:ℝ) * (1 * ‖v k‖) := cs k (fun l => win e (y l)) zero_le_one (le_of_eq (by simp [win_norm h]))
  have mD (k) : mag (X k - X' k) ≤ √(n:ℝ) * (θ * ‖v k‖) := by
    have : X k - X' k = fun l => ⟪v k, win e (y l) - win e (t l)⟫ := by funext l; simp only [hX, hX', Pi.sub_apply, inner_sub_right]
    rw [this]; exact cs k _ θ0 g3
  have sub : Finset.range p ⊆ Finset.range N := Finset.range_subset_range.mpr hN
  have z0 (k) (hk : k ∉ Finset.range p) : v k = 0 := vz k (not_lt.mp fun l => hk (Finset.mem_range.mpr l))
  have t1 : tale N v (tie e (Expose.lft q ξ) y) = ∑ k ∈ Finset.range p, (√(n:ℝ))⁻¹ * (Expose.lft q ξ k ⬝ᵥ X k) := by
    unfold tale
    rw [← Finset.sum_subset sub fun k _ hk => by rw [z0 k hk, inner_zero_left]]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold tie
    rw [inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => inner_smul_right _ _ _
  have t2 : (√((n:ℝ) * d))⁻¹ * ∑ l, ⟪W l, y l⟫ = ∑ k ∈ Finset.range p, (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) := by
    rw [← Finset.mul_sum]
    congr 1
    have e1 (l) : ⟪W l, y l⟫ = ∑ k ∈ Finset.range p, Expose.img q ξ k l * A k l := by
      rw [hy]; unfold rows
      rw [← Finset.sum_subset sub fun k _ hk => by rw [z0 k hk, smul_zero], inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, real_inner_comm]
    simp only [e1]
    rw [Finset.sum_comm]; rfl
  have split : (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) + ⟪W l, y l⟫ - mean (top e)) = (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) - mean (top e)) + (√((n:ℝ) * d))⁻¹ * ∑ l, ⟪W l, y l⟫ := by
    rw [← mul_add, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun l _ => by ring
  have part (k) (hk : k ∈ Finset.range p) : |(√(n:ℝ))⁻¹ * (Expose.lft q ξ k ⬝ᵥ X k) + (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) - ⟪v k, z k⟫| ≤ (α + 2 * θ + (τ + α + κ) * β) * ‖v k‖ + 2 * η := by
    have hk' := Finset.mem_range.mp hk
    obtain ⟨a1, a2, a3⟩ := g0 k hk'
    set b := Expose.lft q ξ k with hb
    have mb : mag b = 1 := lft_mag ξ q k a2
    have mu : mag (u k) ≤ 2 := by
      have : u k = b - (b - u k) := by abel
      rw [this]; exact (mag_sub _ _).trans (by linarith)
    have b1 := dot_scaled n0 a3 (mX k) α0
    have b2 := dot_scaled n0 mu (mD k) (by norm_num)
    have b3 := dot_scaled n0 a3 (mA k) α0
    have b4 : |(√((n:ℝ) * d))⁻¹ * (((Expose.len q ξ k - √d) • b - comb q ξ k) ⬝ᵥ A k)| ≤ (τ + κ) * (β * ‖v k‖) := by
      have m : mag ((√(d:ℝ))⁻¹ • ((Expose.len q ξ k - √d) • b - comb q ξ k)) ≤ τ + κ := by
        rw [mag_smul, abs_of_pos (inv_pos.mpr d1), inv_mul_le_iff₀ d1]
        refine (mag_sub _ _).trans ?_
        rw [mag_smul, mb, mul_one]
        linarith [g1 k hk', g2 k hk']
      have := dot_scaled n0 m (mA k) (by positivity)
      rwa [smul_dotProduct, smul_eq_mul, ← mul_assoc, ← mul_inv, ← Real.sqrt_mul (Nat.cast_nonneg n)] at this
    have im : (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) = (√(n:ℝ))⁻¹ * (b ⬝ᵥ A k) + (√((n:ℝ) * d))⁻¹ * (((Expose.len q ξ k - √d) • b - comb q ξ k) ⬝ᵥ A k) + (√((n:ℝ) * d))⁻¹ * ((ξ k).2 ⬝ᵥ A k) := by
      rw [img_split ξ q k a1]
      simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have : (√((n:ℝ) * d))⁻¹ * √d = (√(n:ℝ))⁻¹ := by rw [Real.sqrt_mul (Nat.cast_nonneg n)]; field_simp
      rw [← this]; ring
    have u5 : (√(n:ℝ))⁻¹ * (u k ⬝ᵥ fun l => ⟪v k, win e (t l)⟫ + ⟪v k, W l⟫) = (√(n:ℝ))⁻¹ * (u k ⬝ᵥ X' k) + (√(n:ℝ))⁻¹ * (u k ⬝ᵥ A k) := by
      rw [← mul_add, ← dotProduct_add]; rfl
    have g5' := g5 k hk'
    rw [u5] at g5'
    have all : (√(n:ℝ))⁻¹ * (b ⬝ᵥ X k) + (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) - ⟪v k, z k⟫ = (√(n:ℝ))⁻¹ * ((b - u k) ⬝ᵥ X k) + (√(n:ℝ))⁻¹ * (u k ⬝ᵥ (X k - X' k)) + (√(n:ℝ))⁻¹ * ((b - u k) ⬝ᵥ A k) +
        (√((n:ℝ) * d))⁻¹ * (((Expose.len q ξ k - √d) • b - comb q ξ k) ⬝ᵥ A k) + (√((n:ℝ) * d))⁻¹ * ((ξ k).2 ⬝ᵥ A k) + ((√(n:ℝ))⁻¹ * (u k ⬝ᵥ X' k) + (√(n:ℝ))⁻¹ * (u k ⬝ᵥ A k) - ⟪v k, z k⟫) := by
      rw [im]; simp only [sub_dotProduct, dotProduct_sub]; ring
    rw [all]
    have g4' := g4 k hk'
    have tr (a b c d e f : ℝ) : |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    refine (tr _ _ _ _ _ _).trans ?_
    linarith
  have fin : (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) + ⟪W l, y l⟫ - mean (top e)) - tale p v z = ((√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) - mean (top e)) - tale N v (tie e (Expose.lft q ξ) y)) +
      ∑ k ∈ Finset.range p, ((√(n:ℝ))⁻¹ * (Expose.lft q ξ k ⬝ᵥ X k) + (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) - ⟪v k, z k⟫) := by
    have a : ∑ k ∈ Finset.range p, ((√(n:ℝ))⁻¹ * (Expose.lft q ξ k ⬝ᵥ X k) + (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) - ⟪v k, z k⟫) =
        ∑ k ∈ Finset.range p, (√(n:ℝ))⁻¹ * (Expose.lft q ξ k ⬝ᵥ X k) + ∑ k ∈ Finset.range p, (√((n:ℝ) * d))⁻¹ * (Expose.img q ξ k ⬝ᵥ A k) - tale p v z := by
      rw [← Finset.sum_add_distrib]; unfold tale; rw [← Finset.sum_sub_distrib]
    rw [split, t1, t2, a]; ring
  rw [fin]
  exact (abs_add_le _ _).trans (add_le_add F ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum part)))
end GaussianCenters
#print axioms GaussianCenters.perform
