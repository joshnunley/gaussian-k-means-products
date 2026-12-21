import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real
noncomputable section
namespace FiveCenters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One row of a rank-one Gram matrix, evaluated in direction x. -/
def gram (v x : E) : ℝ := inner ℝ v x ^ 2

def mass (v : ℕ → E) (m : ℕ) := ∑ i ∈ range m, ‖v i‖ ^ 2

def score (v z : ℕ → E) (m : ℕ) := ∑ i ∈ range m, inner ℝ (v i) (z i)

def gramSum (z : ℕ → E) (m : ℕ) (x : E) := ∑ i ∈ range m, gram (z i) x

/-- C j already incorporates the frame gramSum of length j, before request j. -/
def fits (z : ℕ → E) (m : ℕ) (C : ℕ → E → ℝ) (L : E → ℝ) : Prop :=
  ∀ j < m, ∀ x, gramSum z (j+1) x ≤ C j x + L x

theorem gram_nonneg (v x : E) : 0 ≤ gram v x := sq_nonneg _

theorem gram_scale (v x : E) (a : ℝ) : gram (a • v) x = a^2 * gram v x := by
  simp only [gram, real_inner_smul_left, mul_pow]

theorem prefix_step (z : ℕ → E) (m : ℕ) (x : E) :
    gramSum z (m+1) x = gramSum z m x + gram (z m) x := sum_range_succ _ _

theorem pair_scale (v z : E) (a : ℝ) :
    inner ℝ (a • v) (a • z) = a^2 * inner ℝ v z := by
  rw [real_inner_smul_left, real_inner_smul_right]; ring

theorem split_gram (v x : E) {a b : ℝ} (h : a^2+b^2=1) :
    gram (a • v) x + gram (b • v) x = gram v x := by
  rw [gram_scale, gram_scale, ← add_mul, h, one_mul]

theorem split_value (v z : E) {a b : ℝ} (h : a^2+b^2=1) :
    inner ℝ (a • v) (a • z) + inner ℝ (b • v) (b • z) = inner ℝ v z := by
  rw [pair_scale, pair_scale, ← add_mul, h, one_mul]

theorem split_first (z x : E) {a b s u : ℝ} (h : a^2+b^2=1)
    (h0 : s + gram z x ≤ u) : s + gram (a • z) x ≤ u := by
  linarith [split_gram z x h, gram_nonneg (b • z) x]

theorem projection_price (z x : E) {a b : ℝ} (h : 0 < b) :
    2*a*inner ℝ z x ≤ b*‖z‖^2 + (a^2/b)*‖x‖^2 := by
  have ht := sq_nonneg ‖b • z - a • x‖
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right] at ht
  field_simp
  nlinarith

end FiveCenters

#print axioms FiveCenters.gram_nonneg
#print axioms FiveCenters.gram_scale
#print axioms FiveCenters.prefix_step
#print axioms FiveCenters.pair_scale
#print axioms FiveCenters.split_gram
#print axioms FiveCenters.split_value
#print axioms FiveCenters.split_first
#print axioms FiveCenters.projection_price
