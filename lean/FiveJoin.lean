import FiveCold
import PursuitSpinLow
/-! **Joining the first steps of a path.** The values up to a jump time are replaced by their average.
The cost does not go up, and the matrices of the cost at zero and after the jump time stay the same. -/
open MeasureTheory Set Filter Matrix
open Projection.Law
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

theorem split_range {n k m : ℕ} (h : n = k + m) (f : ℕ → ℝ) : ∑ j ∈ Finset.range n, f j = ∑ j ∈ Finset.range k, f j + ∑ j ∈ Finset.range m, f (k + j) := by
  subst h; exact Finset.sum_range_add f k m

/-- The log determinant grows at least at the rate given by an upper bound. -/
theorem logdet_rise {X Y D : Mt r} (hX : X.PosDef) (hY : Y.PosSemidef) (h : X + Y ≤ D) : (D⁻¹ * Y).trace ≤ Real.log (X + Y).det - Real.log X.det := by
  have pd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (X + t • Y).PosDef := hX.add_posSemidef (hY.smul ht.1)
  have e := Projection.Scale.price_line pd
  rw [← e]
  have c : ContinuousOn (fun t : ℝ => ((X + t • Y)⁻¹ * Y).trace) (Icc 0 1) := by
    intro t ht
    have a : ContinuousAt (fun t : ℝ => (X + t • Y)⁻¹) t := by
      have d : (X + t • Y).det ≠ 0 := (pd t ht).det_pos.ne'
      have c1 : Continuous fun t : ℝ => (X + t • Y).det := by fun_prop
      have c2 : Continuous fun t : ℝ => (X + t • Y).adjugate := by fun_prop
      have b1 : ContinuousAt (fun t : ℝ => ((X + t • Y).det)⁻¹) t := c1.continuousAt.inv₀ d
      have b2 := b1.smul c2.continuousAt
      refine b2.congr (Eventually.of_forall fun u => ?_)
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    exact ((Continuous.matrix_trace continuous_id).continuousAt.comp ((a.mul continuousAt_const))).continuousWithinAt
  have k : ∫ _ in (0:ℝ)..1, (D⁻¹ * Y).trace = (D⁻¹ * Y).trace := by simp
  rw [← k]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const (c.intervalIntegrable_of_Icc zero_le_one) fun t ht => ?_
  have le : X + t • Y ≤ D := by
    refine le_trans ?_ h
    have : 0 ≤ (1 - t) • Y := smul_nonneg (by linarith [ht.2]) (nonneg_iff_posSemidef.mpr hY)
    have q : X + Y - (X + t • Y) = (1 - t) • Y := by module
    rw [← sub_nonneg, q]; exact this
  have i := Projection.Scale.inv_mono (pd t ht) le
  have := trace_mul_nonneg (nonneg_iff_posSemidef.mp (sub_nonneg.mpr i)) hY
  rw [Matrix.sub_mul, trace_sub] at this
  linarith

section room
variable (p : Path r)

/-- The matrix of the cost on a step. -/
def D (j : ℕ) : Mt r := 1 - p.E j

theorem D_at {j : ℕ} (hj : j ≤ p.l) : p.C (p.tm j) = D p j := by
  refine p.C_at le_rfl ?_
  rcases hj.eq_or_lt with rfl | h
  · rw [Path.tm, Path.tm, dif_pos (Nat.lt_succ_self _), dif_neg (lt_irrefl _)]; exact p.below _
  · exact p.tm_lt (Nat.lt_succ_self j) (by omega)

theorem D_pos {j : ℕ} (hj : j ≤ p.l) : (D p j).PosDef := by
  have := p.resolvent.gap (p.l - j) (by omega)
  rwa [show p.l - (p.l - j) = j by omega] at this

theorem D_step {j : ℕ} (hj : j < p.l) : D p j = D p (j + 1) + p.tm (j + 1) • p.jump (j + 1) := by
  have := p.resolvent.step j hj
  rw [← this, D, D]; abel

theorem D_anti {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.l) : D p j ≤ D p i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine le_trans ?_ (ih (by omega))
    rw [D_step p (show k < p.l by omega)]
    exact le_add_of_nonneg_right (smul_nonneg (p.tm_nonneg _) (nonneg_iff_posSemidef.mpr (p.jump_psd _)))

/-- The log determinants of the steps. -/
def ld (j : ℕ) : ℝ := Real.log (D p j).det

theorem jump_zero : p.jump 0 = p.q 0 := by rw [Path.jump, dif_pos (Nat.succ_pos _)]; rfl

/-- The cost as a finite sum. -/
theorem A_sum : 2 * p.A = ((D p 0)⁻¹ * p.q 0).trace + ld p p.l + ∑ j ∈ Finset.range p.l, (ld p j - ld p (j + 1)) / p.tm (j + 1) := by
  rw [p.A_eq, Projection.Scale.cost2, jump_zero]
  simp only [one_smul, one_mul]; rfl
end room

/-! ### The joined path -/
section join
variable (p : Path r) (i : Fin (p.l + 1))

/-- The average of the path up to a jump time. -/
def front : Mt r := ∑ j ∈ Finset.range (i + 1), (1 - p.tm j / p.s i) • p.jump j

theorem tm_fin (j : Fin (p.l + 1)) : p.tm j = p.s j := by rw [Path.tm, dif_pos j.2]
theorem jump_fin (j : Fin (p.l + 1)) : p.jump j = p.inc j := by rw [Path.jump, dif_pos j.2]

theorem q_sum (j : Fin (p.l + 1)) : p.q j = ∑ k ∈ Finset.range (j + 1), p.jump k := by
  have h := diff_upto 0 p.q j
  rw [sub_zero] at h
  rw [← h, ← inc_diff]
  have a := Finset.sum_range (n := p.l + 1) fun k => if k ≤ (j:ℕ) then p.jump k else 0
  have b : ∑ k ∈ Finset.range (p.l + 1), (if k ≤ (j:ℕ) then p.jump k else 0) = ∑ k ∈ Finset.range (j + 1), p.jump k := by
    rw [← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; have := j.2; omega
  rw [← b, a]
  exact Finset.sum_congr rfl fun k _ => by rw [jump_fin]; rfl

variable (hi : 0 < i)
include hi

theorem s_pos : 0 < p.s i := by rw [← p.start]; exact p.increasing hi

theorem ratio {j : ℕ} (hj : j ≤ i) : 0 ≤ 1 - p.tm j / p.s i := by
  rw [sub_nonneg, div_le_one (s_pos p i hi), ← tm_fin]; exact p.tm_mono hj

theorem front_psd : (front p i).PosSemidef := posSemidef_sum _ fun j hj => (p.jump_psd j).smul (ratio p i hi (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

theorem front_le {j : Fin (p.l + 1)} (h : i ≤ j) : (p.q j - front p i).PosSemidef := by
  have a : p.q j - front p i = ∑ k ∈ Finset.range (j + 1), (if k < i + 1 then p.tm k / p.s i else 1) • p.jump k := by
    rw [q_sum, front]
    have e : ∑ k ∈ Finset.range (i + 1), (1 - p.tm k / p.s i) • p.jump k = ∑ k ∈ Finset.range (j + 1), (if k < i + 1 then 1 - p.tm k / p.s i else 0) • p.jump k := by
      rw [← Finset.sum_subset (Finset.range_mono (show (i:ℕ) + 1 ≤ j + 1 from Nat.succ_le_succ h))]
      · exact Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]
      · intro k _ hk; rw [if_neg (Finset.mem_range.not.mp hk), zero_smul]
    rw [e, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> module
  rw [a]
  refine posSemidef_sum _ fun k _ => (p.jump_psd k).smul ?_
  split_ifs
  · exact div_nonneg (p.tm_nonneg _) (s_pos p i hi).le
  · exact zero_le_one

/-- The path with its first steps joined. -/
def join : Path r where
  l := p.l
  s := p.s
  q j := if j < i then front p i else p.q j
  start := p.start
  increasing := p.increasing
  below := p.below
  psd := by rw [if_pos hi]; exact front_psd p i hi
  mono j := by
    by_cases a : j.succ < i
    · rw [if_pos a, if_pos (Fin.castSucc_lt_succ.trans a), sub_self]; exact PosSemidef.zero
    · rw [if_neg a]
      split_ifs with b
      · exact front_le p i hi (not_lt.mp a)
      · exact p.mono j
  last := by rw [if_neg (not_lt.mpr (Fin.le_last i))]; exact p.last

theorem join_tm (j : ℕ) : (join p i hi).tm j = p.tm j := rfl

theorem join_before {t : ℝ} (h0 : 0 ≤ t) (h : t < p.s i) : (join p i hi).at' t = front p i := by
  obtain ⟨j, hj⟩ := last_jump p h0
  rw [at_value (join p i hi) (j := j) hj]
  exact if_pos (not_le.mp fun c => absurd ((hj i).mpr c) (not_le.mpr h))

theorem join_after {t : ℝ} (h : p.s i ≤ t) : (join p i hi).at' t = p.at' t := by
  obtain ⟨j, hj⟩ := last_jump p ((s_pos p i hi).le.trans h)
  rw [at_value (join p i hi) (j := j) hj, at_value p hj]
  exact if_neg (not_lt.mpr ((hj i).mp h))

omit hi in
theorem entry_int (p : Path r) (a b : Fin r) {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (h2 : 0 ≤ y) (h3 : y ≤ 1) : IntervalIntegrable (fun v => p.at' v a b) volume x y :=
  (along_int (fun R => R a b) p).mono_set (by
    rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨h0, h1⟩ ⟨h2, h3⟩)

theorem front_int (a b : Fin r) : ∫ v in (0:ℝ)..(p.s i), p.at' v a b = p.s i * front p i a b := by
  have S0 := s_pos p i hi
  have S1 := (p.below i).le
  have one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∫ v in (0:ℝ)..(p.s i), (if s ≤ v then (1:ℝ) else 0) = max (p.s i) s - s := by
    have a := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := p.s i) (c := 1) (μ := volume) (f := fun v => if s ≤ v then (1:ℝ) else 0)
      ((after_int s).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le S0.le]; exact Icc_subset_Icc_right S1))
      ((after_int s).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le S1]; exact Icc_subset_Icc_left S0.le))
    rw [Path.part_int h1 zero_le_one, Path.part_int h1 S1, max_eq_right h0] at a
    linarith
  have e (v : ℝ) : p.at' v a b = ∑ j, (if p.s j ≤ v then (1:ℝ) else 0) * p.inc j a b := by
    rw [Path.at', Matrix.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum fun j _ => ((after_int _).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le S0.le]; exact Icc_subset_Icc_right S1)).mul_const _]
  simp only [intervalIntegral.integral_mul_const]
  have w (j : Fin (p.l + 1)) : ∫ v in (0:ℝ)..(p.s i), (if p.s j ≤ v then (1:ℝ) else 0) = if (j:ℕ) < i + 1 then p.s i * (1 - p.tm j / p.s i) else 0 := by
    rw [one (by rw [← tm_fin]; exact p.tm_nonneg _) (p.below j).le, tm_fin]
    split_ifs with h
    · rw [max_eq_left (p.increasing.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp h)))]; field_simp
    · rw [max_eq_right (p.increasing.monotone (Fin.le_def.mpr (by omega))), sub_self]
  simp only [w]
  have f := Finset.sum_range (n := p.l + 1) fun j => (if j < (i:ℕ) + 1 then p.s i * (1 - p.tm j / p.s i) else 0) * p.jump j a b
  simp only [jump_fin] at f
  rw [← f, front, Matrix.sum_apply, Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (show (i:ℕ) + 1 ≤ p.l + 1 from i.2))]
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj), Matrix.smul_apply, smul_eq_mul]; ring
  · intro j _ hj; rw [if_neg (Finset.mem_range.not.mp hj), zero_mul]

theorem join_C_after {t : ℝ} (h : p.s i ≤ t) (h1 : t ≤ 1) : (join p i hi).C t = p.C t := by
  rw [Path.C, Path.C, join_after p i hi h]
  congr 1
  ext a b
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le h1] at hv
  simp only [join_after p i hi (h.trans hv.1)]

theorem join_C_before {t : ℝ} (h0 : 0 ≤ t) (h : t < p.s i) : (join p i hi).C t = p.C 0 := by
  have S0 := s_pos p i hi
  have S1 := (p.below i).le
  ext a b
  have e1 : ∫ v in t..1, (join p i hi).at' v a b = (p.s i - t) * front p i a b + ∫ v in (p.s i)..1, p.at' v a b := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (entry_int _ a b h0 (h.le.trans S1) S0.le S1) (entry_int _ a b S0.le S1 zero_le_one le_rfl)]
    congr 1
    · rw [intervalIntegral.integral_of_le h.le, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (g := fun _ => front p i a b) fun v hv => by simp only [join_before p i hi (h0.trans hv.1.le) hv.2], ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h.le]
      simp
    · refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le S1] at hv
      simp only [join_after p i hi hv.1]
  have e2 : ∫ v in (0:ℝ)..1, p.at' v a b = p.s i * front p i a b + ∫ v in (p.s i)..1, p.at' v a b := by
    rw [← front_int p i hi, intervalIntegral.integral_add_adjacent_intervals (entry_int _ a b le_rfl zero_le_one S0.le S1) (entry_int _ a b S0.le S1 zero_le_one le_rfl)]
  simp only [Path.C, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, zero_mul, join_before p i hi h0 h, e1, e2]
  ring

theorem join_D {j : ℕ} (hj : j ≤ p.l) : D (join p i hi) j = if j < i then D p 0 else D p j := by
  have c := D_at (join p i hi) (j := j) hj
  rw [← c, join_tm]
  have z : p.C 0 = D p 0 := by have := D_at p (Nat.zero_le _); rwa [p.tm_zero] at this
  have q : p.tm j = p.s ⟨j, Nat.lt_succ_of_le hj⟩ := tm_fin p ⟨j, _⟩
  split_ifs with h
  · rw [join_C_before p i hi (p.tm_nonneg _) (by rw [q]; exact p.increasing (Fin.lt_def.mpr h)), z]
  · rw [join_C_after p i hi (by rw [q]; exact p.increasing.monotone (Fin.le_def.mpr (not_lt.mp h))) (p.tm_le_one _), D_at p hj]

/-- **Joining does not raise the cost.** -/
theorem join_A : (join p i hi).A ≤ p.A := by
  have S0 := s_pos p i hi
  have a := A_sum (join p i hi)
  have b := A_sum p
  have hl : (i:ℕ) ≤ p.l := Nat.lt_succ_iff.mp i.2
  have hi' : 0 < (i:ℕ) := Fin.lt_def.mp hi
  have q0 : (join p i hi).q 0 = front p i := if_pos hi
  have d0 : D (join p i hi) 0 = D p 0 := by rw [join_D p i hi (Nat.zero_le _), if_pos hi']
  have l1 {j : ℕ} (hj : j ≤ p.l) : ld (join p i hi) j = if j < i then ld p 0 else ld p j := by
    rw [ld, join_D p i hi hj]; split_ifs <;> rfl
  rw [q0, d0, show (join p i hi).l = p.l from rfl, l1 le_rfl, if_neg (not_lt.mpr hl)] at a
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hl
  have tail : ∑ j ∈ Finset.range p.l, (ld (join p i hi) j - ld (join p i hi) (j + 1)) / (join p i hi).tm (j + 1) = (ld p 0 - ld p i) / p.s i + ∑ j ∈ Finset.range m, (ld p (i + j) - ld p (i + j + 1)) / p.tm (i + j + 1) := by
    rw [split_range hm]
    congr 1
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi'.ne'
      rw [hk, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, join_tm, l1 (by omega), l1 (by omega), if_pos (by omega), if_neg (by omega), ← tm_fin p i, hk]
      intro j hj
      have := Finset.mem_range.mp hj
      rw [l1 (by omega), l1 (by omega), if_pos (by omega), if_pos (by omega), sub_self, zero_div]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [l1 (by omega), l1 (by omega), if_neg (by omega), if_neg (by omega), join_tm]
  have tail' : ∑ j ∈ Finset.range p.l, (ld p j - ld p (j + 1)) / p.tm (j + 1) = ∑ j ∈ Finset.range i, (ld p j - ld p (j + 1)) / p.tm (j + 1) + ∑ j ∈ Finset.range m, (ld p (i + j) - ld p (i + j + 1)) / p.tm (i + j + 1) := by
    rw [split_range hm]
  rw [tail] at a
  rw [tail'] at b
  have M : ((D p 0)⁻¹ * front p i).trace = ((D p 0)⁻¹ * p.q 0).trace + ∑ j ∈ Finset.range i, (1 - p.tm (j + 1) / p.s i) * ((D p 0)⁻¹ * p.jump (j + 1)).trace := by
    rw [front, Finset.sum_range_succ', p.tm_zero, zero_div, sub_zero, one_smul, jump_zero, Matrix.mul_add, trace_add, add_comm, Finset.mul_sum, trace_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have T : (ld p 0 - ld p i) / p.s i = ∑ j ∈ Finset.range i, (ld p j - ld p (j + 1)) / p.s i := by rw [← Finset.sum_div, Finset.sum_range_sub']
  have key : ∑ j ∈ Finset.range i, (1 - p.tm (j + 1) / p.s i) * ((D p 0)⁻¹ * p.jump (j + 1)).trace + ∑ j ∈ Finset.range i, (ld p j - ld p (j + 1)) / p.s i ≤ ∑ j ∈ Finset.range i, (ld p j - ld p (j + 1)) / p.tm (j + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have jl : j < p.l := by omega
    have t0 : 0 < p.tm (j + 1) := p.resolvent.pos j jl
    have ra := ratio p i hi (show j + 1 ≤ i by omega)
    have g := logdet_rise (D_pos p (show j + 1 ≤ p.l by omega)) ((p.jump_psd (j + 1)).smul t0.le) (D := D p 0) (by rw [← D_step p jl]; exact D_anti p (Nat.zero_le _) jl.le)
    rw [← D_step p jl, Matrix.mul_smul, trace_smul, smul_eq_mul] at g
    change _ ≤ ld p j - ld p (j + 1) at g
    have h := mul_le_mul_of_nonneg_left g (show 0 ≤ (1 - p.tm (j + 1) / p.s i) / p.tm (j + 1) from div_nonneg ra t0.le)
    have e1 : (1 - p.tm (j + 1) / p.s i) / p.tm (j + 1) * (p.tm (j + 1) * ((D p 0)⁻¹ * p.jump (j + 1)).trace) = (1 - p.tm (j + 1) / p.s i) * ((D p 0)⁻¹ * p.jump (j + 1)).trace := by field_simp
    have e2 : (1 - p.tm (j + 1) / p.s i) / p.tm (j + 1) * (ld p j - ld p (j + 1)) = (ld p j - ld p (j + 1)) / p.tm (j + 1) - (ld p j - ld p (j + 1)) / p.s i := by field_simp
    rw [e1, e2] at h
    linarith
  rw [M, T] at a
  linarith
end join
end GaussianCenters
#print axioms GaussianCenters.join_A
