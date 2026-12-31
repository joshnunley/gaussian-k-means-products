import FivePsi
/-! **Bounds for the integrals** `∫ φ^{p+1} ψ^{2i}` by finite sums of rational numbers. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Interval
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- The inverse of `√(2π)`. -/
def unitth : ℝ := (√(2 * Real.pi))⁻¹

theorem unitth_pos : 0 < unitth := by unfold unitth; positivity
theorem unitth_sq : unitth ^ 2 = (2 * Real.pi)⁻¹ := by rw [unitth, inv_pow, Real.sq_sqrt (by positivity)]

/-- The integral of a power of the density. -/
theorem brew_start (n : ℕ) : brew n n 0 = unitth ^ n / √(n + 1) := by
  rw [brew_eq, Nat.sub_self]
  have a (x : ℝ) : grain (n + 1) 0 0 x = unitth ^ (n + 1) * Real.exp (-((n + 1 : ℝ) / 2) * x ^ 2) := by
    simp only [grain, pow_zero, one_mul, mul_one, bell_eq]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast; ring
  simp only [a]
  rw [integral_const_mul, integral_gaussian, pow_succ, show Real.pi / ((n + 1 : ℝ) / 2) = 2 * Real.pi / (n + 1) by field_simp, Real.sqrt_div (by positivity)]
  have : unitth * √(2 * Real.pi) = 1 := inv_mul_cancel₀ (by positivity)
  rw [mul_assoc, mul_div_assoc', this, mul_one_div]

theorem brew_diag (n : ℕ) : ∀ a, brew n n (2 * a) = brew n n 0 * (odds a / (n + 1 : ℝ) ^ a)
  | 0 => by simp [odds]
  | a + 1 => by
    rw [show 2 * (a + 1) = 2 * a + 2 by ring, brew_step, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, brew_diag n a, odds, pow_succ]
    push_cast
    field_simp

/-- The integrals with the centered distribution function. -/
def heft (p j : ℕ) : ℝ := ∫ x, bell x ^ p * psi x ^ j ∂gaussianReal 0 1

/-- The terms of the series. -/
def sigt (p i m : ℕ) : ℚ := pw (2 * i) m * (odds (i + m) / ((p + 2 * i + 1 : ℕ) : ℚ) ^ (i + m))

/-- Their bounds. -/
def ridge (p i m : ℕ) : ℚ := (i:ℚ) ^ m / m.factorial * (odds (i + m) / ((p + 2 * i + 1 : ℕ) : ℚ) ^ (i + m))

theorem sigt_nonneg (p i m : ℕ) : 0 ≤ sigt p i m := mul_nonneg (pw_nonneg _ _) (by positivity)
theorem sigt_le (p i m : ℕ) : (sigt p i m : ℝ) ≤ ridge p i m := by
  rw [sigt, ridge]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have := pw_le (2 * i) m
  push_cast at this
  rwa [mul_div_cancel_left₀ _ (two_ne_zero)] at this

/-- The sigq of the bounds from an index on. -/
def sigq (p i M : ℕ) : ℚ := i * (2 * (i + M) + 1) / ((M + 1) * (p + 2 * i + 1))

theorem ridge_nonneg (p i m : ℕ) : 0 ≤ ridge p i m := by unfold ridge; positivity

theorem ridge_step {p i M : ℕ} (hi : 1 ≤ i) (k : ℕ) : ridge p i (M + k) ≤ ridge p i M * sigq p i M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ridge p i (M + (k + 1)) = ridge p i (M + k) * (i * (2 * (i + (M + k)) + 1) / ((M + k + 1) * (p + 2 * i + 1))) := by
      rw [ridge, ridge, show M + (k + 1) = M + k + 1 by ring, show i + (M + k + 1) = i + (M + k) + 1 by ring, Nat.factorial_succ, odds, pow_succ, pow_succ]
      have : ((M + k).factorial : ℚ) ≠ 0 := by exact_mod_cast (M + k).factorial_ne_zero
      push_cast
      field_simp
    have q : ((i:ℚ) * (2 * (i + (M + k)) + 1) / ((M + k + 1) * (p + 2 * i + 1))) ≤ sigq p i M := by
      rw [sigq, div_le_div_iff₀ (by positivity) (by positivity)]
      have i1 : (1:ℚ) ≤ i := by exact_mod_cast hi
      have : ((2:ℚ) * (i + (M + k)) + 1) * (M + 1) ≤ (2 * (i + M) + 1) * (M + k + 1) := by
        have : (0:ℚ) ≤ k * (2 * i - 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
        nlinarith
      calc (i:ℚ) * (2 * (i + (M + k)) + 1) * ((M + 1) * (p + 2 * i + 1)) = (2 * (i + (M + k)) + 1) * (M + 1) * (i * (p + 2 * i + 1)) := by ring
        _ ≤ (2 * (i + M) + 1) * (M + k + 1) * (i * (p + 2 * i + 1)) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring
    rw [e, pow_succ, ← mul_assoc]
    exact mul_le_mul ih q (by positivity) (mul_nonneg (ridge_nonneg _ _ _) (pow_nonneg (by unfold sigq; positivity) _))

theorem geo_tail {t : ℕ → ℝ} {M : ℕ} {A q : ℝ} (t0 : ∀ m, 0 ≤ t m) (q0 : 0 ≤ q) (q1 : q < 1) (b : ∀ k, t (M + k) ≤ A * q ^ k) :
    Summable t ∧ ∑' m, t m ≤ ∑ m ∈ Finset.range M, t m + A / (1 - q) := by
  have g := (hasSum_geometric_of_lt_one q0 q1).mul_left A
  have b' (k : ℕ) : t (k + M) ≤ A * q ^ k := by rw [add_comm]; exact b k
  have s : Summable fun k => t (k + M) := g.summable.of_nonneg_of_le (fun k => t0 _) b'
  have s' := (summable_nat_add_iff M).mp s
  refine ⟨s', ?_⟩
  rw [← s'.sum_add_tsum_nat_add M]
  refine add_le_add le_rfl ((s.tsum_le_tsum b' g.summable).trans (le_of_eq ?_))
  rw [g.tsum_eq, div_eq_mul_inv]

theorem sigt_tail {p i M : ℕ} (hi : 1 ≤ i) (h : sigq p i M < 1) : (Summable fun m => (sigt p i m : ℝ)) ∧
    ∑' m, (sigt p i m : ℝ) ≤ ∑ m ∈ Finset.range M, (sigt p i m : ℝ) + (ridge p i M : ℝ) / (1 - (sigq p i M : ℝ)) := by
  refine geo_tail (fun m => by exact_mod_cast sigt_nonneg p i m) ?_ (by exact_mod_cast h) fun k => (sigt_le p i _).trans ?_
  · exact_mod_cast (show (0:ℚ) ≤ sigq p i M by unfold sigq; positivity)
  · exact_mod_cast ridge_step hi k

theorem heft_sum {p i : ℕ} (s : Summable fun m => (sigt p i m : ℝ)) : heft p (2 * i) = brew (p + 2 * i) (p + 2 * i) 0 * ∑' m, (sigt p i m : ℝ) := by
  set n := p + 2 * i with hn
  let F : ℕ → ℝ → ℝ := fun m x => (pw (2 * i) m : ℝ) * grain n (n - n) (2 * (i + m)) x
  have Fi (m) : Integrable (F m) (gaussianReal 0 1) := (grain_tempered n (n - n) (2 * (i + m))).int.const_mul _
  have Fn (m x) : 0 ≤ F m x := by
    refine mul_nonneg (by exact_mod_cast pw_nonneg _ _) ?_
    rw [grain]
    exact mul_nonneg ((even_two_mul _).pow_nonneg x) (mul_nonneg (pow_nonneg (bell_pos x).le _) (pow_nonneg (cdf_nonneg x) _))
  have Fv (m) : ∫ x, F m x ∂gaussianReal 0 1 = brew n n 0 * sigt p i m := by
    change ∫ x, (pw (2 * i) m : ℝ) * grain n (n - n) (2 * (i + m)) x ∂gaussianReal 0 1 = _
    rw [integral_const_mul]
    change (pw (2 * i) m : ℝ) * brew n n (2 * (i + m)) = _
    rw [brew_diag, sigt, ← hn]
    push_cast; ring
  have key := hasSum_integral_of_summable_integral_norm Fi (by
    refine (s.mul_left (brew n n 0)).congr fun m => ?_
    rw [← Fv]
    exact integral_congr_ae (Eventually.of_forall fun x => (Real.norm_of_nonneg (Fn m x)).symm))
  simp only [Fv] at key
  rw [← tsum_mul_left, key.tsum_eq, heft]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have a := ((pw_sum (x ^ 2) (2 * i)).1.mul_left (x ^ (2 * i) * bell x ^ n)).tsum_eq
  change bell x ^ p * psi x ^ (2 * i) = ∑' m, F m x
  have b (m) : F m x = x ^ (2 * i) * bell x ^ n * ((pw (2 * i) m : ℝ) * (x ^ 2) ^ m) := by
    simp only [F, grain, Nat.sub_self, pow_zero, mul_one]
    rw [← pow_mul, mul_add, pow_add]; ring
  simp only [b]
  rw [a, psi_eq, hn, pow_add]; ring

/-- **Two-sided bounds.** -/
theorem heft_bounds {p i M : ℕ} (hi : 1 ≤ i) (h : sigq p i M < 1) {L U : ℚ} (lo : L ≤ ∑ m ∈ Finset.range M, sigt p i m) (up : ∑ m ∈ Finset.range M, sigt p i m + ridge p i M / (1 - sigq p i M) ≤ U) :
    unitth ^ (p + 2 * i) / √((p + 2 * i : ℕ) + 1) * L ≤ heft p (2 * i) ∧ heft p (2 * i) ≤ unitth ^ (p + 2 * i) / √((p + 2 * i : ℕ) + 1) * U := by
  obtain ⟨s, t⟩ := sigt_tail hi h
  rw [heft_sum s, brew_start]
  have c : 0 ≤ unitth ^ (p + 2 * i) / √((p + 2 * i : ℕ) + 1) := div_nonneg (pow_nonneg unitth_pos.le _) (Real.sqrt_nonneg _)
  refine ⟨mul_le_mul_of_nonneg_left ?_ c, mul_le_mul_of_nonneg_left (t.trans ?_) c⟩
  swap
  · have := (Rat.cast_le (K := ℝ)).mpr up
    push_cast at this; exact this
  refine le_trans ?_ (s.sum_le_tsum (Finset.range M) fun m _ => by exact_mod_cast sigt_nonneg p i m)
  exact_mod_cast lo

theorem heft_zero (p : ℕ) : heft p 0 = unitth ^ p / √(p + 1) := by
  rw [← brew_start, heft, brew, Nat.sub_self]
  simp [grain]

theorem heft_odd (p i : ℕ) : heft p (2 * i + 1) = 0 := by
  have a : heft p (2 * i + 1) = ∫ x, bell x ^ (p + 1) * psi x ^ (2 * i + 1) := by
    rw [heft, normal_integral]; exact integral_congr_ae (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
  have b := integral_neg_eq_self (fun x : ℝ => bell x ^ (p + 1) * psi x ^ (2 * i + 1)) volume
  simp only [bell_neg, psi_neg, (show Odd (2 * i + 1) from ⟨i, rfl⟩).neg_pow, mul_neg, integral_neg] at b
  rw [a]; linarith

theorem heft_int (p j : ℕ) : Integrable (fun x => bell x ^ p * psi x ^ j) (gaussianReal 0 1) := by
  refine Integrable.of_bound ((bell_cont.pow p).mul (psi_cont.pow j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos (bell_pos x)]
  exact mul_le_one₀ (pow_le_one₀ (bell_pos x).le (bell_le x)) (by positivity) (pow_le_one₀ (abs_nonneg _) ((psi_abs x).trans (by norm_num)))

/-- **The expansion** of the mixed integrals. -/
theorem brew_heft (r p : ℕ) : brew r p 0 = ∑ j ∈ Finset.range (r - p + 1), (1 / 2) ^ (r - p - j) * (r - p).choose j * heft p j := by
  have e (x : ℝ) : grain p (r - p) 0 x = ∑ j ∈ Finset.range (r - p + 1), (1 / 2) ^ (r - p - j) * (r - p).choose j * (bell x ^ p * psi x ^ j) := by
    rw [grain, show cdf x = psi x + 1 / 2 by rw [psi]; ring, add_pow, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [brew]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => (heft_int p j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- The coefficients as lists, for evaluation. -/
def prow (M : ℕ) : ℕ → List ℚ
  | 0 => (List.range M).map fun m => if m = 0 then 1 else 0
  | j + 1 => (List.range M).map fun m => ((List.range (m + 1)).map fun i => (prow M j).getD i 0 * (1 / (odds (m - i + 1) : ℚ))).sum

theorem range_sum (f : ℕ → ℚ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, range_sum f n, Finset.sum_range_succ]; simp

theorem map_get (f : ℕ → ℚ) {M m : ℕ} (h : m < M) : ((List.range M).map f).getD m 0 = f m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

theorem prow_get (M : ℕ) : ∀ (j m : ℕ), m < M → (prow M j).getD m 0 = pw j m
  | 0, m, h => by rw [prow, map_get _ h, pw]
  | j + 1, m, h => by
    rw [prow, map_get _ h, range_sum, pw]
    exact Finset.sum_congr rfl fun i hi => by rw [prow_get M j i (lt_of_lt_of_le (Finset.mem_range.mp hi) h)]

/-- The finite sum by lists. -/
def psum (p i M : ℕ) : ℚ := ((List.range M).map fun m => (prow M (2 * i)).getD m 0 * (odds (i + m) / ((p + 2 * i + 1 : ℕ) : ℚ) ^ (i + m))).sum

theorem psum_eq (p i M : ℕ) : psum p i M = ∑ m ∈ Finset.range M, sigt p i m := by
  rw [psum, range_sum]
  exact Finset.sum_congr rfl fun m hm => by rw [prow_get M _ m (Finset.mem_range.mp hm), sigt]

/-- The check of the bounds. -/
def fits (p i M : ℕ) (L U : ℚ) : Prop := sigq p i M < 1 ∧ L ≤ psum p i M ∧ psum p i M + ridge p i M / (1 - sigq p i M) ≤ U

instance (p i M : ℕ) (L U : ℚ) : Decidable (fits p i M L U) := by unfold fits; infer_instance

theorem fits_bounds {p i M : ℕ} {L U : ℚ} (hi : 1 ≤ i) (h : fits p i M L U) :
    unitth ^ (p + 2 * i) / √((p + 2 * i : ℕ) + 1) * L ≤ heft p (2 * i) ∧ heft p (2 * i) ≤ unitth ^ (p + 2 * i) / √((p + 2 * i : ℕ) + 1) * U := by
  obtain ⟨a, b, c⟩ := h
  rw [psum_eq] at b c
  exact heft_bounds hi a b c

theorem fit_test : fits 1 1 20 0.4806 0.4807 := by decide +kernel
end GaussianCenters
#print axioms GaussianCenters.fits_bounds
#print axioms GaussianCenters.fit_test
