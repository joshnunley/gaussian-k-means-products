import FiveField
import FiveShell
import FivePop
/-! **The training value of all tuples of sites**: far sites do not help, and near sites follow the population. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ}

/-- The training value `J_n` of a tuple of sites. -/
def value (X : Fin n → Fin d → ℝ) (A : Fin (r + 1) → Ev d) : ℝ := (n:ℝ)⁻¹ * ∑ l, worth A (X l)

theorem worth_ge (A : Fin (r + 1) → Ev d) (x : Fin d → ℝ) (j) : x ⬝ᵥ (A j).ofLp - ‖A j‖ ^ 2 / 2 ≤ worth A x := Finset.le_sup' (fun j => x ⬝ᵥ (A j).ofLp - ‖A j‖ ^ 2 / 2) (Finset.mem_univ j)
theorem worth_le {A : Fin (r + 1) → Ev d} {x : Fin d → ℝ} {c : ℝ} (h : ∀ j, x ⬝ᵥ (A j).ofLp - ‖A j‖ ^ 2 / 2 ≤ c) : worth A x ≤ c := Finset.sup'_le _ _ fun j _ => h j

/-! ### Far sites -/

/-- A site pulled back to the ball. -/
def pull (R : ℝ) (v : Ev d) : Ev d := if ‖v‖ ≤ R then v else (R / ‖v‖) • v

theorem pull_norm {R : ℝ} (hR : 0 ≤ R) (v : Ev d) : ‖pull R v‖ ≤ R := by
  unfold pull
  split_ifs with h
  · exact h
  · have p : 0 < ‖v‖ := hR.trans_lt (not_le.mp h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ p.ne']

/-- Pulling back costs at most the square of the part above the radius. -/
theorem pull_cost {R : ℝ} (hR : 0 ≤ R) (v : Ev d) (hv : R < ‖v‖) (x : Fin d → ℝ) :
    x ⬝ᵥ v.ofLp - ‖v‖ ^ 2 / 2 ≤ x ⬝ᵥ (pull R v).ofLp - ‖pull R v‖ ^ 2 / 2 + above R (x ⬝ᵥ (‖v‖⁻¹ • v).ofLp) ^ 2 / 2 := by
  have p : 0 < ‖v‖ := hR.trans_lt hv
  have np : ‖pull R v‖ = R := by
    rw [pull, if_neg (not_le.mpr hv), norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ p.ne']
  set s := x ⬝ᵥ (‖v‖⁻¹ • v).ofLp with hs
  have e1 : x ⬝ᵥ v.ofLp = ‖v‖ * s := by rw [hs, ofLp_smul, dotProduct_smul, smul_eq_mul]; field_simp
  have e2 : x ⬝ᵥ (pull R v).ofLp = R * s := by
    rw [pull, if_neg (not_le.mpr hv), hs, ofLp_smul, ofLp_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp
  rw [e1, e2, np]
  unfold above
  rcases le_total (s - R) 0 with k | k
  · rw [max_eq_right k]; nlinarith
  · rw [max_eq_left k]; nlinarith [sq_nonneg (s - ‖v‖)]

theorem value_pull {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 ≤ τ) {X : Fin n → Fin d → ℝ} (hX : ∀ v : Ev d, ‖v‖ = 1 → ∑ l, above R (X l ⬝ᵥ v.ofLp) ^ 2 ≤ τ * n) (A : Fin (r + 1) → Ev d) :
    value X A ≤ value X (fun j => pull R (A j)) + (r + 1) * τ / 2 := by
  let w (j : Fin (r + 1)) (l : Fin n) : ℝ := if R < ‖A j‖ then above R (X l ⬝ᵥ (‖A j‖⁻¹ • A j).ofLp) ^ 2 else 0
  have w0 (j l) : 0 ≤ w j l := by simp only [w]; split_ifs <;> positivity
  have one (l) : worth A (X l) ≤ worth (fun j => pull R (A j)) (X l) + ∑ j, w j l / 2 := by
    refine worth_le fun j => ?_
    have a := worth_ge (fun j => pull R (A j)) (X l) j
    have b := Finset.single_le_sum (f := fun j => w j l / 2) (fun j _ => div_nonneg (w0 j l) (by norm_num)) (Finset.mem_univ j)
    refine le_trans ?_ (add_le_add a b)
    by_cases h : R < ‖A j‖
    · simp only [w, if_pos h]; exact pull_cost hR _ h _
    · simp only [w, if_neg h, pull, if_pos (not_lt.mp h)]; simp
  have two (j) : ∑ l, w j l ≤ τ * n := by
    by_cases h : R < ‖A j‖
    · simp only [w, if_pos h]
      exact hX _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hR.trans_lt h).ne'])
    · simp only [w, if_neg h, Finset.sum_const_zero]; positivity
  have s := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => one l
  rw [Finset.sum_add_distrib, Finset.sum_comm] at s
  have t : ∑ j, ∑ l, w j l / 2 ≤ (r + 1) * (τ * n / 2) := by
    refine (Finset.sum_le_sum fun j _ => (?_ : ∑ l, w j l / 2 ≤ τ * n / 2)).trans_eq ?_
    · rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (two j) (by norm_num)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  unfold value
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · subst n0; simp; positivity
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have q := mul_le_mul_of_nonneg_left (s.trans (add_le_add le_rfl t)) (inv_nonneg.mpr n1.le)
  refine q.trans_eq ?_
  field_simp

/-! ### Near sites as a field with a modulus -/

/-- The squared length, cut at one. -/
def cutsq (t : ℝ) : ℝ := min t 1 ^ 2
theorem cutsq_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : |cutsq s - cutsq t| ≤ 2 * |s - t| := by
  unfold cutsq
  have a : |min s 1 - min t 1| ≤ |s - t| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans_eq ?_
    simp
  have b : |min s 1 + min t 1| ≤ 2 := by
    rw [abs_of_nonneg (add_nonneg (le_min hs zero_le_one) (le_min ht zero_le_one))]
    linarith [min_le_right s 1, min_le_right t 1]
  rw [show min s 1 ^ 2 - min t 1 ^ 2 = (min s 1 + min t 1) * (min s 1 - min t 1) by ring, abs_mul]
  exact mul_le_mul b a (abs_nonneg _) (by norm_num)

/-- One site of a flat parameter. -/
def col (a : Pr d (r + 1)) (j : Fin (r + 1)) : Ev d := toLp 2 fun i => a (i, j)
/-- A tuple of sites as a flat parameter. -/
def pack (A : Fin (r + 1) → Ev d) : Pr d (r + 1) := toLp 2 fun p => A p.2 p.1

theorem col_pack (A : Fin (r + 1) → Ev d) (j) : col (pack A) j = A j := rfl

theorem norm_cols (a : Pr d (r + 1)) : ‖a‖ ^ 2 = ∑ j, ‖col a j‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [EuclideanSpace.real_norm_sq_eq]; rfl

theorem col_le (a : Pr d (r + 1)) (j) : ‖col a j‖ ≤ ‖a‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [norm_cols]; exact Finset.single_le_sum (f := fun j => ‖col a j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem col_cross (a : Pr d (r + 1)) (x : Fin d → ℝ) (j) : cross a x j = x ⬝ᵥ (col a j).ofLp := by
  rw [cross_apply, dotProduct_comm]; rfl

/-- The row value of a flat parameter at scale `ρ`, with cut squares. -/
def near (ρ : ℝ) (a : Pr d (r + 1)) (p : Unit × (Fin d → ℝ)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => ρ * cross a p.2 j - ρ ^ 2 * cutsq ‖col a j‖ / 2

theorem near_worth {ρ : ℝ} (hρ : 0 ≤ ρ) {a : Pr d (r + 1)} (ha : ‖a‖ ≤ 1) (p : Unit × (Fin d → ℝ)) : near ρ a p = worth (fun j => ρ • col a j) p.2 := by
  unfold near worth
  refine Finset.sup'_congr _ rfl fun j _ => ?_
  rw [col_cross, cutsq, min_eq_left ((col_le a j).trans ha), norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ, ofLp_smul, dotProduct_smul, smul_eq_mul]; ring

theorem near_slide {ρ : ℝ} (hρ : 0 ≤ ρ) (ν : Measure Unit) [IsProbabilityMeasure ν] : Slide (ρ + ρ ^ 2) ν (near (d := d) (r := r) ρ) := by
  have sub (a b : Pr d (r + 1)) (p : Unit × (Fin d → ℝ)) : near ρ a p ≤ near ρ b p + (ρ + ρ ^ 2) * (‖cross (a - b) p.2‖ + ‖a - b‖) := by
    refine Finset.sup'_le _ _ fun j _ => ?_
    have g := Finset.le_sup' (fun j => ρ * cross b p.2 j - ρ ^ 2 * cutsq ‖col b j‖ / 2) (Finset.mem_univ j)
    change _ ≤ near ρ b p at g
    have c1 : cross a p.2 j - cross b p.2 j ≤ ‖cross (a - b) p.2‖ := by
      have e : cross (a - b) p.2 j = cross a p.2 j - cross b p.2 j := by
        rw [col_cross, col_cross, col_cross, ← dotProduct_sub]; rfl
      rw [← e]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ j))
    have c2 : cutsq ‖col b j‖ - cutsq ‖col a j‖ ≤ 2 * ‖a - b‖ := by
      refine (le_abs_self _).trans ((cutsq_lip (norm_nonneg _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [norm_sub_rev]
      exact col_le (a - b) j
    have d1 := mul_le_mul_of_nonneg_left c1 hρ
    have d2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg ρ)
    have n1 := norm_nonneg (cross (a - b) p.2)
    have n2 := norm_nonneg (a - b)
    nlinarith [mul_nonneg hρ n2, mul_nonneg (sq_nonneg ρ) n1]
  have cr (a : Pr d (r + 1)) (j) : Measurable fun p : Unit × (Fin d → ℝ) => cross a p.2 j := by
    simp only [col_cross]; unfold dotProduct; fun_prop
  have ms (a : Pr d (r + 1)) : Measurable (near (d := d) (r := r) ρ a) := by
    have : near (d := d) (r := r) ρ a = Finset.univ.sup' Finset.univ_nonempty fun j (p : Unit × (Fin d → ℝ)) => ρ * cross a p.2 j - ρ ^ 2 * cutsq ‖col a j‖ / 2 := by
      funext p; rw [Finset.sup'_apply]; rfl
    rw [this]
    exact Finset.measurable_sup' _ fun j _ => ((cr a j).const_mul _).sub_const _
  have le (a b : Pr d (r + 1)) (p : Unit × (Fin d → ℝ)) : |near ρ a p - near ρ b p| ≤ (ρ + ρ ^ 2) * (‖cross (a - b) p.2‖ + ‖a - b‖) := by
    have s1 := sub a b p
    have s2 := sub b a p
    have e1 : ‖cross (b - a) p.2‖ = ‖cross (a - b) p.2‖ := by
      have : cross (b - a) p.2 = -cross (a - b) p.2 := by
        ext j
        change _ = -(cross (a - b) p.2 j)
        rw [col_cross, col_cross, ← dotProduct_neg]; congr 1
        funext i; change b (i, j) - a (i, j) = -(a (i, j) - b (i, j)); ring
      rw [this, norm_neg]
    rw [e1, norm_sub_rev b a] at s2
    rw [abs_le]; constructor <;> linarith
  refine ⟨ms, fun a => ?_, le⟩
  have z (p : Unit × (Fin d → ℝ)) : near ρ (0 : Pr d (r + 1)) p = 0 := by
    have q (j : Fin (r + 1)) : ρ * cross (0 : Pr d (r + 1)) p.2 j - ρ ^ 2 * cutsq ‖col (0 : Pr d (r + 1)) j‖ / 2 = 0 := by
      have e : col (0 : Pr d (r + 1)) j = 0 := by ext i; rfl
      rw [col_cross, e]; simp [cutsq]
    simp only [near, q, Finset.sup'_const]
  rcases (norm_nonneg a).eq_or_lt with e | ne
  · have : a = 0 := norm_eq_zero.mp e.symm
    rw [this]
    exact (integrable_zero _ _ _).congr (Eventually.of_forall fun p => (z p).symm)
  have hv := rush_heavy (ν := ν) ne
  refine (hv.self.const_mul ((ρ + ρ ^ 2) * ‖a‖)).mono' (ms a).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  have s := le a 0 p
  rw [z, sub_zero, sub_zero] at s
  refine s.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have q0 : 0 ≤ ‖cross a p.2‖ / ‖a‖ := by positivity
  have q1 : ‖cross a p.2‖ + ‖a‖ = ‖a‖ * (‖cross a p.2‖ / ‖a‖ + 1) := by field_simp
  rw [q1]
  refine mul_le_mul_of_nonneg_left ?_ ne.le
  rw [rush]
  nlinarith
end GaussianCenters
