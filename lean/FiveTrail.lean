import FiveCore
/-! **Products yield feasible lists.** With probability tending to one, uniformly over the returned frame, its score is the
value of a feasible list, up to a multiple of the square root of the number of products per dimension. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm Frame0 stair rate)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The constant in front of the square root. -/
def slope (e : Fin (r + 1) → Ev r) : ℝ := crown e + 1 + √(168 * r) + 1

/-- The list of a frame reproduces its score up to `s` and is feasible at slack `ε`. -/
def Faithful (e : Fin (r + 1) → Ev r) (d N : ℕ) (B : ℕ → Fin n → ℝ) (y : Fin n → Ev r) (v : ℕ → Ev r) (s ε : ℝ) : Prop :=
  |(√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) - mean (top e)) - tale N v (tie e B y)| ≤ s ∧ Feasible e N (ε • 1) v (tie e B y)

/-- The regular event. -/
structure Regular (e : Fin (r + 1) → Ev r) (h : Simplex r e) (W : Finset (Ev r)) (σ δ τ ε₁ ε' : ℝ) (N : ℕ) (q : ℕ → Expose.Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) : Prop where
  lens : ∀ k < N, Expose.lft q ξ k ≠ 0 → |Expose.len q ξ k - √d| ≤ τ * √d
  stairs : ∀ a : ℕ → ℝ, stair (Expose.lft q ξ) (fun k => (ξ k).2) N a ⬝ᵥ stair (Expose.lft q ξ) (fun k => (ξ k).2) N a ≤ 48 * δ * d / n * n * ∑ k ∈ Finset.range N, a k ^ 2
  blurs : ∀ v : ℕ → Ev r, gram v (Finset.range N) = 1 → ∑ l, blur h σ (tally v (Finset.range N) ξ l) ≤ n * ε₁
  steers : ∀ w ∈ W, ∀ v : ℕ → Ev r, gram v (Finset.range N) = 1 → ∀ j < N, ∀ c : ℕ → ℝ, ∑ k ∈ Finset.range N, c k ^ 2 ≤ 1 →
    ∑ l, blend (Expose.lft q ξ) j c l * ⟪w, soft h σ (tally v (Finset.range N) ξ l)⟫ ≤ √n * (√(agree (fun x => ⟪w, soft h σ x⟫) (gram v (Finset.range j))) + 2 * ε')
  drift : ∀ v : ℕ → Ev r, gram v (Finset.range N) = 1 → |(√((n : ℝ) * N))⁻¹ * ∑ l, (top e (tally v (Finset.range N) ξ l) - mean (top e))| ≤ crown e + 1

theorem gram_mono (v : ℕ → Ev r) {j N : ℕ} (h : j ≤ N) : gram v (Finset.range j) ≤ gram v (Finset.range N) := by
  rw [le_iff]
  have : gram v (Finset.range N) - gram v (Finset.range j) = gram v (Finset.range N \ Finset.range j) := by
    unfold gram
    rw [← Finset.sum_sdiff (Finset.range_subset_range.mpr h), add_sub_cancel_right]
  rw [this]; exact gram_pos _ _

theorem unit_form (w : Ev r) (hw : ‖w‖ = 1) (ε : ℝ) : w.ofLp ⬝ᵥ (ε • (1 : Mt r)) *ᵥ w.ofLp = ε := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    have := EuclideanSpace.real_norm_sq_eq w
    rw [hw] at this
    simp only [dotProduct, ← sq]; linarith
  rw [this, mul_one]

theorem slack_sum {ε η a x x' c c' : ℝ} (hε : 0 < ε) (ε1 : ε ≤ 1) (hη : 0 ≤ η) (η1 : η ≤ ε / 20) (a0 : 0 ≤ a) (f1 : x ≤ x' + 2 * (ε / 20)) (f2 : c' ≤ c + 2 * (ε / 20))
    (f3 : x' ≤ (√a + 2 * (ε / 20) + η) ^ 2) (f4 : a ≤ c' + 3 * (ε / 20)) (f5 : c' ≤ 1) : x ≤ c + ε := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ, ε = 20 * ρ := ⟨ε / 20, by ring⟩
  rw [mul_div_cancel_left₀ _ (by norm_num)] at *
  have a1 := Real.sq_sqrt a0
  have a3 := Real.sqrt_nonneg a
  have a2 : √a ≤ 1 + 3 * ρ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have b : (√a + 2 * ρ + η) ^ 2 ≤ (√a + 3 * ρ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have c1 : ρ * √a ≤ ρ * (1 + 3 * ρ) := mul_le_mul_of_nonneg_left a2 (by linarith)
  nlinarith

theorem faithful_of (h : Simplex r e) (n0 : 0 < n) (d0 : 0 < d) {W : Finset (Ev r)} {σ δ τ ε ε₁ η : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (δ1 : δ ≤ 4) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 6 * √δ) (hε : 0 < ε) (ε1 : ε ≤ 1) (hη : 0 < η) (η1 : η ≤ ε / 20) (η2 : η * (37 * √r) ≤ √δ)
    (W1 : ∀ w ∈ W, ‖w‖ = 1) (W2 : ∀ w : Ev r, ‖w‖ = 1 → ∃ w' ∈ W, ‖w - w'‖ ≤ ε / 20)
    (b1 : ∫ x, blur h σ x ∂gau (1 : Mt r) ≤ (ε / 20) ^ 2) (b2 : ε₁ ≤ η ^ 2 / 12) {K : ℝ} (hK : K = (r + 1) * (2 / σ) * (37 * √r) * √((d:ℝ) / n)) (K1 : 4 * K + 4 * K ^ 2 ≤ η ^ 2 / 2)
    {N : ℕ} (hN : (N:ℝ) ≤ δ * d) {q : ℕ → Expose.Query (Fin n) (Fin d)} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} (g : Regular e h W σ δ τ ε₁ (ε / 20) N q ξ)
    {v : ℕ → Ev r} (hv : gram v (Finset.range N) = 1) (hz : ∀ k, Expose.rgt q ξ k = 0 → v k = 0) :
    Faithful e d N (Expose.lft q ξ) (rows q ξ N v) v (slope e * √δ) ε := by
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast h.pos
  have sδ : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have sδ0 : 0 < √δ := Real.sqrt_pos.mpr hδ
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have B := Expose.frame_lft q ξ
  -- the remainder
  have s1 : ∑ l, ‖stray q ξ N v l‖ ^ 2 ≤ d * (√(168 * r) * √δ) ^ 2 := by
    refine (stray_sq q ξ hv g.lens g.stairs).trans ?_
    have t2 := pow_le_pow_left₀ τ0 τ1 2
    rw [mul_pow, sδ] at t2
    rw [mul_pow, sδ, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ n1.ne']
    nlinarith [mul_le_mul_of_nonneg_right t2 (show (0:ℝ) ≤ d * r by positivity)]
  have s2 : ∑ l, ‖√d • ∑ k ∈ Finset.range N, Expose.lft q ξ k l • v k + stray q ξ N v l‖ ^ 2 ≤ d * (37 * √r) ^ 2 := by
    refine (move_sq q ξ hv s1).trans (mul_le_mul_of_nonneg_left ?_ d1.le)
    rw [mul_pow, mul_pow, sδ, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  have ye := rows_eq q ξ (N := N) hz
  have s3 : ∑ l, ‖rows q ξ N v l - tally v (Finset.range N) ξ l‖ ^ 2 ≤ d * (37 * √r) ^ 2 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_)) s2
    rw [ye l, add_sub_cancel_left]
  obtain ⟨m1, m2⟩ := win_moves h n0 hσ rfl (by positivity : (0:ℝ) ≤ 37 * √r) s3 (g.blurs v hv)
  rw [← hK] at m1 m2
  have m1' : ∑ l, ‖win e (rows q ξ N v l) - soft h σ (tally v (Finset.range N) ξ l)‖ ^ 2 ≤ n * η ^ 2 := m1.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg K, sq_nonneg η]) n1.le)
  have m2' : ∑ l, ‖win e (rows q ξ N v l) - win e (tally v (Finset.range N) ξ l)‖ ^ 2 ≤ n * η ^ 2 := m2.trans (mul_le_mul_of_nonneg_left (by nlinarith) n1.le)
  refine ⟨?_, hv, fun j hj => ?_⟩
  · have led := ledger h n0 d0 (mean (top e)) (κ := √(168 * r) * √δ) (H := 37 * √r) (by positivity) (by positivity) hη.le ye s1 s2 m2'
    refine led.trans ?_
    have dr : |(√((n:ℝ) * d))⁻¹ * ∑ l, (top e (tally v (Finset.range N) ξ l) - mean (top e))| ≤ √δ * (crown e + 1) := by
      rcases Nat.eq_zero_or_pos N with z | Np
      · exfalso
        have := congrArg trace hv
        rw [z, gram_trace] at this
        simp at this
        linarith
      have N1 : (0:ℝ) < N := Nat.cast_pos.mpr Np
      have e1 : (√((n:ℝ) * d))⁻¹ = √((N:ℝ) / d) * (√((n:ℝ) * N))⁻¹ := by
        rw [Real.sqrt_mul n1.le, Real.sqrt_mul n1.le, Real.sqrt_div N1.le]
        have := (Real.sqrt_pos.mpr N1).ne'
        field_simp
      rw [e1, mul_assoc, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul (Real.sqrt_le_sqrt ((div_le_iff₀ d1).mpr hN)) (g.drift v hv) (abs_nonneg _) sδ0.le
    unfold slope
    nlinarith
  · have R0 : 0 ≤ gram v (Finset.range j) := (gram_pos v _).nonneg
    have R1 : gram v (Finset.range j) ≤ 1 := hv ▸ gram_mono v hj.le
    refine le_of_units (gram_herm _ _) ((forecast_herm _).add (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])) fun w hw => ?_
    obtain ⟨w', hw', near⟩ := W2 w hw
    have u' := W1 w' hw'
    have f1 := form_near (gram_pos (tie e (Expose.lft q ξ) (rows q ξ N v)) (Finset.range (j + 1))) (fun x hx => tie_bessel h n0 B j _ hx) (by positivity : 0 < ε / 20) hw u' near
    have f2 := form_near (forecast_pos h (gram v (Finset.range j))) (fun x hx => forecast_le_one h _ hx) (by positivity : 0 < ε / 20) u' hw (by rwa [norm_sub_rev])
    have f3 := tie_quad h n0 B hj (y := rows q ξ N v) (s := fun l => soft h σ (tally v (Finset.range N) ξ l)) u' hη.le (g.steers w' hw' v hv j hj) m1'
    have f4 := soft_agree h hσ (by positivity : 0 < ε / 20) b1 R0 R1 u'
    have f5 := forecast_le_one h (gram v (Finset.range j)) u'
    set a := agree (fun x => ⟪w', soft h σ x⟫) (gram v (Finset.range j)) with ha
    have a0 : 0 ≤ a := by rw [ha, agree_guess]; exact integral_nonneg fun _ => sq_nonneg _
    rw [add_mulVec, dotProduct_add, unit_form w hw]
    exact slack_sum hε ε1 hη.le η1 a0 f1 f2 f3 f4 f5
end GaussianCenters
