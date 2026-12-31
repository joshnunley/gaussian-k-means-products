import FiveConst
/-! **The polynomial inequalities** for five to eight centers. -/
open MeasureTheory ProbabilityTheory Set Filter
open Projection.Law
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- A concave function of `x` that is positive at both ends is positive in between. -/
theorem between {l u v x S : ℝ} (h1 : u ≤ x) (h2 : x ≤ v) (f1 : S + u ^ 2 < l * u) (f2 : S + v ^ 2 < l * v) : S + x ^ 2 < l * x := by
  rcases h1.eq_or_lt with rfl | h1
  · exact f1
  have a : 0 < (v - u) * (l * x - S - x ^ 2) := by
    have e : (v - u) * (l * x - S - x ^ 2) = (v - x) * (l * u - S - u ^ 2) + (x - u) * (l * v - S - v ^ 2) + (x - u) * (v - x) * (v - u) := by ring
    rw [e]
    have x0 : 0 < x - u := sub_pos.mpr h1
    have y0 : 0 ≤ v - x := sub_nonneg.mpr h2
    have := mul_nonneg y0 (sub_nonneg.mpr f1.le)
    have := mul_pos x0 (sub_pos.mpr f2)
    have := mul_nonneg (mul_nonneg x0.le y0) (show 0 ≤ v - u by linarith)
    nlinarith
  have := pos_of_mul_pos_right a (by linarith)
  linarith

theorem bern_three {a b c d q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b0 : 0 < a) (b1 : 0 < a + b / 3) (b2 : 0 < a + 2 * b / 3 + c / 3) (b3 : 0 < a + b + c + d) : 0 < a + b * q + c * q ^ 2 + d * q ^ 3 := by
  have e : a + b * q + c * q ^ 2 + d * q ^ 3 = a * (1 - q) ^ 3 + (a + b / 3) * (3 * q * (1 - q) ^ 2) + (a + 2 * b / 3 + c / 3) * (3 * q ^ 2 * (1 - q)) + (a + b + c + d) * q ^ 3 := by ring
  rw [e]
  have p : 0 ≤ 1 - q := by linarith
  rcases h0.eq_or_lt with rfl | q0
  · simpa using b0
  · have := mul_pos b3 (pow_pos q0 3)
    have := mul_nonneg b0.le (pow_nonneg p 3)
    have := mul_nonneg b1.le (show 0 ≤ 3 * q * (1 - q) ^ 2 by positivity)
    have := mul_nonneg b2.le (show 0 ≤ 3 * q ^ 2 * (1 - q) by positivity)
    linarith

theorem bern_four {a b c d f q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b0 : 0 < a) (b1 : 0 < a + b / 4) (b2 : 0 < a + b / 2 + c / 6) (b3 : 0 < a + 3 * b / 4 + c / 2 + d / 4) (b4 : 0 < a + b + c + d + f) :
    0 < a + b * q + c * q ^ 2 + d * q ^ 3 + f * q ^ 4 := by
  have e : a + b * q + c * q ^ 2 + d * q ^ 3 + f * q ^ 4 = a * (1 - q) ^ 4 + (a + b / 4) * (4 * q * (1 - q) ^ 3) + (a + b / 2 + c / 6) * (6 * q ^ 2 * (1 - q) ^ 2) + (a + 3 * b / 4 + c / 2 + d / 4) * (4 * q ^ 3 * (1 - q)) + (a + b + c + d + f) * q ^ 4 := by ring
  rw [e]
  have p : 0 ≤ 1 - q := by linarith
  rcases h0.eq_or_lt with rfl | q0
  · simpa using b0
  · have := mul_pos b4 (pow_pos q0 4)
    have := mul_nonneg b0.le (pow_nonneg p 4)
    have := mul_nonneg b1.le (show 0 ≤ 4 * q * (1 - q) ^ 3 by positivity)
    have := mul_nonneg b2.le (show 0 ≤ 6 * q ^ 2 * (1 - q) ^ 2 by positivity)
    have := mul_nonneg b3.le (show 0 ≤ 4 * q ^ 3 * (1 - q) by positivity)
    linarith

/-- The lower end for `l = 4`. -/
theorem low_four {α a b q : ℝ} (q0 : 0 < q) (y1 : α * q < 1)
    (G : 0 < 2 * (α ^ 2 - a) + (4 * (α * a) - b - 3 * α ^ 3) * q + (2 * (α * b) - 2 * (α ^ 2 * a)) * q ^ 2 + (-(α ^ 2 * b)) * q ^ 3) :
    (4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3) + (1 / (1 - α * q)) ^ 2 < 5 * (1 / (1 - α * q)) := by
  have p : 0 < 1 - α * q := by linarith
  have k := mul_pos (pow_pos q0 2) G
  have e : 5 * (1 / (1 - α * q)) - (1 / (1 - α * q)) ^ 2 - (4 + 3 * α * q + 2 * a * q ^ 2 + b * q ^ 3) =
      (q ^ 2 * (2 * (α ^ 2 - a) + (4 * (α * a) - b - 3 * α ^ 3) * q + (2 * (α * b) - 2 * (α ^ 2 * a)) * q ^ 2 + (-(α ^ 2 * b)) * q ^ 3)) / (1 - α * q) ^ 2 := by
    field_simp; ring
  have := div_pos k (pow_pos p 2)
  rw [← e] at this; linarith

/-- The lower end for `l = 5`. -/
theorem low_five {α a b c q : ℝ} (q0 : 0 < q) (y1 : α * q < 1)
    (G : 0 < 3 * (α ^ 2 - a) + (6 * (α * a) - 2 * b - 4 * α ^ 3) * q + (4 * (α * b) - c - 3 * (α ^ 2 * a)) * q ^ 2 + (2 * (α * c) - 2 * (α ^ 2 * b)) * q ^ 3 + (-(α ^ 2 * c)) * q ^ 4) :
    (5 + 4 * α * q + 3 * a * q ^ 2 + 2 * b * q ^ 3 + c * q ^ 4) + (1 / (1 - α * q)) ^ 2 < 6 * (1 / (1 - α * q)) := by
  have p : 0 < 1 - α * q := by linarith
  have k := mul_pos (pow_pos q0 2) G
  have e : 6 * (1 / (1 - α * q)) - (1 / (1 - α * q)) ^ 2 - (5 + 4 * α * q + 3 * a * q ^ 2 + 2 * b * q ^ 3 + c * q ^ 4) =
      (q ^ 2 * (3 * (α ^ 2 - a) + (6 * (α * a) - 2 * b - 4 * α ^ 3) * q + (4 * (α * b) - c - 3 * (α ^ 2 * a)) * q ^ 2 + (2 * (α * c) - 2 * (α ^ 2 * b)) * q ^ 3 + (-(α ^ 2 * c)) * q ^ 4)) / (1 - α * q) ^ 2 := by
    field_simp; ring
  have := div_pos k (pow_pos p 2)
  rw [← e] at this; linarith

/-- The upper end. -/
theorem high_end {l h S A B : ℝ} (hA : A ≤ 1 / h) (hB : 1 / h ≤ B) (fA : S + A ^ 2 < l * A) (fB : S + B ^ 2 < l * B) : S + (1 / h) ^ 2 < l * (1 / h) := between hA hB fA fB
end GaussianCenters
#print axioms GaussianCenters.low_five
