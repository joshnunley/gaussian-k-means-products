import FiveFree
/-! **The limit without a cut.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ} {C K L B : ℝ}

/-- One size of the system, from above. -/
theorem open_up [Nonempty Y] (h : Loose C F) (cen : ∀ y, mean (onScores F y) = 0) {T : ℝ} (hT : 0 ≤ T) {p q : ℝ} (hpq : p.HolderConjugate q) {n d : ℕ} (hd : r ≤ d) (d0 : 0 < d) (n0 : 0 < n) (small : |q * √((d : ℝ) / n)| ≤ 1)
    (ρ : Measure (St d (Fin r))) [IsProbabilityMeasure ρ] :
    free F ν ρ n √((d : ℝ) / n) / d ≤ p⁻¹ * (free (core T F) ν ρ n (p * √((d : ℝ) / n)) / d) + q * tail (rest T F) ν := by
  have s := free_split (ν := ν) (core_loose h hT) (rest_loose h hT) (rest_cen h cen hT) hd (ρ := ρ) (n := n) hpq small
  have e : (fun y x => core T F y x + rest T F y x) = F := by funext y x; simp [rest]
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have np : (0:ℝ) < n := Nat.cast_pos.mpr n0
  rw [e, Real.sq_sqrt (by positivity)] at s
  have := div_le_div_of_nonneg_right s dp.le
  refine this.trans_eq ?_
  field_simp

/-- One size of the system, from below. -/
theorem open_down [Nonempty Y] (h : Loose C F) (cen : ∀ y, mean (onScores F y) = 0) {T : ℝ} (hT : 0 ≤ T) {p q : ℝ} (hpq : p.HolderConjugate q) {n d : ℕ} (hd : r ≤ d) (d0 : 0 < d) (n0 : 0 < n) (small : |q * √((d : ℝ) / n)| ≤ 1)
    (ρ : Measure (St d (Fin r))) [IsProbabilityMeasure ρ] :
    p * (free (core T F) ν ρ n (p⁻¹ * √((d : ℝ) / n)) / d) - p * q * tail (rest T F) ν ≤ free F ν ρ n √((d : ℝ) / n) / d := by
  have p1 := hpq.lt
  have pp := hpq.pos
  have qp := hpq.symm.pos
  have ip : |-p⁻¹| ≤ 1 := by rw [abs_neg, abs_of_pos (inv_pos.mpr pp)]; exact inv_le_one_of_one_le₀ p1.le
  have hr := rest_loose h hT
  have c : ∫ z, -p⁻¹ * rest T F z.1 z.2 ∂ν.prod (gauss (Fin r)) = 0 := by rw [integral_const_mul, rest_cen h cen hT, mul_zero]
  have s := free_split (ν := ν) (h.mul p⁻¹) (hr.mul (-p⁻¹)) c hd (ρ := ρ) (n := n) hpq small
  have e : (fun y x => p⁻¹ * F y x + -p⁻¹ * rest T F y x) = fun y x => p⁻¹ * core T F y x := by funext y x; simp only [rest]; ring
  have dp : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have np : (0:ℝ) < n := Nat.cast_pos.mpr n0
  rw [e, free_scale, free_scale, ← mul_assoc, inv_mul_cancel₀ pp.ne', one_mul, Real.sq_sqrt (by positivity)] at s
  have t := tail_scale (ν := ν) hr ip
  have s2 : (n:ℝ) * (q * (d / n) * tail (fun y x => -p⁻¹ * rest T F y x) ν) ≤ d * (q * tail (rest T F) ν) := by
    have e1 : (n:ℝ) * (q * (d / n) * tail (fun y x => -p⁻¹ * rest T F y x) ν) = d * (q * tail (fun y x => -p⁻¹ * rest T F y x) ν) := by field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t qp.le) dp.le
  have s3 := mul_le_mul_of_nonneg_left (s.trans (add_le_add le_rfl s2)) pp.le
  have e2 : p * (p⁻¹ * free F ν ρ n √((d : ℝ) / n) + d * (q * tail (rest T F) ν)) = free F ν ρ n √((d : ℝ) / n) + d * (p * q * tail (rest T F) ν) := by field_simp
  rw [e2] at s3
  have s4 := div_le_div_of_nonneg_right s3 dp.le
  have e3 : (free F ν ρ n √((d : ℝ) / n) + d * (p * q * tail (rest T F) ν)) / d = free F ν ρ n √((d : ℝ) / n) / d + p * q * tail (rest T F) ν := by field_simp
  rw [e3, mul_div_assoc] at s4
  linarith

/-- The limits for multiples near one. -/
theorem cold_multiple {G G' : Matrix (Fin r) (Fin r) ℝ → ℝ} {M ε b : ℝ} (hG : Cap G M) (hG' : Cap G' M) (e : Cap (fun R => G R - G' R) ε) (hb : 0 ≤ b) (hb2 : b ≤ 2) :
    |cold (fun R => b ^ 2 * G' R) - cold G| ≤ ε + 3 * |b - 1| * M := by
  have c1 : Cap (fun R => b ^ 2 * G' R) (4 * M) := fun R h0 h1 => by
    have := hG' R h0 h1
    rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
    exact mul_le_mul (by nlinarith) this (abs_nonneg _) (by norm_num)
  refine cold_near c1 hG fun R h0 h1 => ?_
  have x1 := e R h0 h1
  have x2 := hG' R h0 h1
  have d : b ^ 2 * G' R - G R = -(G R - G' R) + (b ^ 2 - 1) * G' R := by ring
  simp only
  rw [d]
  refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact x1) ?_)
  rw [abs_mul]
  have : |b ^ 2 - 1| ≤ 3 * |b - 1| := by
    have : b ^ 2 - 1 = (b + 1) * (b - 1) := by ring
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  exact mul_le_mul this x2 (abs_nonneg _) (by positivity)
end GaussianCenters
#print axioms GaussianCenters.open_down
#print axioms GaussianCenters.cold_multiple
