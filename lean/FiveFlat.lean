import FiveSame
import FiveReg
import PursuitPathSched
/-! **The scalar path of a path.** Every value is replaced by the multiple of the identity with the same
trace. The cost of a path whose first jump is not early goes up by little when the path is nearly
scalar. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (at_pos at_cap at_mono)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-! ### Log determinants and traces -/

theorem logdet_trace {R : Mt r} (h : R.PosDef) : Real.log R.det ≤ R.trace - r := by
  have d := h.isHermitian.det_eq_prod_eigenvalues
  have t := h.isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at d t
  rw [d, t, Real.log_prod fun i _ => (h.eigenvalues_pos i).ne']
  have : (r:ℝ) = ∑ _i : Fin r, (1:ℝ) := by simp
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => Real.log_le_sub_one_of_pos (h.eigenvalues_pos i)

/-- The mean of the diagonal. -/
def avg (R : Mt r) : ℝ := R.trace / r

theorem avg_one (hr : 0 < r) : avg (1 : Mt r) = 1 := by
  have : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [avg, this]
theorem avg_sub (A B : Mt r) : avg (A - B) = avg A - avg B := by rw [avg, avg, avg, trace_sub, sub_div]
theorem avg_smul (c : ℝ) (A : Mt r) : avg (c • A) = c * avg A := by rw [avg, avg, trace_smul, smul_eq_mul, mul_div_assoc]
theorem avg_mono : Monotone (avg (r := r)) := fun A B h => by
  have := trace_nonneg' (sub_nonneg.mpr h)
  rw [trace_sub] at this
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg r)
theorem avg_trace (hr : 0 < r) (R : Mt r) : R.trace = r * avg R := by
  have : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [avg]; field_simp
theorem avg_pos (hr : 0 < r) {R : Mt r} (h : R.PosDef) : 0 < avg R := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact div_pos h.trace_pos (Nat.cast_pos.mpr hr)
theorem avg_nonneg {R : Mt r} (h : 0 ≤ R) : 0 ≤ avg R := div_nonneg (trace_nonneg' h) (Nat.cast_nonneg r)

/-- **The log determinant is at most that of the scalar matrix with the same trace.** -/
theorem logdet_avg (hr : 0 < r) {R : Mt r} (h : R.PosDef) : Real.log R.det ≤ r * Real.log (avg R) := by
  have c := avg_pos hr h
  have a := logdet_trace (h.smul (inv_pos.mpr c))
  rw [Path.log_det_smul (inv_pos.mpr c) h, Real.log_inv, trace_smul, smul_eq_mul, avg_trace hr, mul_left_comm, inv_mul_cancel₀ c.ne'] at a
  linarith

/-! ### The scalar path -/
section level
variable (hr : 0 < r) (p : Path r)

/-- The scalar path with the same traces. -/
def level : Path r where
  l := p.l
  s := p.s
  q j := avg (p.q j) • 1
  start := p.start
  increasing := p.increasing
  below := p.below
  psd := PosSemidef.one.smul (avg_nonneg (nonneg_iff_posSemidef.mpr p.psd))
  mono j := by
    rw [← sub_smul, ← avg_sub]
    exact PosSemidef.one.smul (avg_nonneg (nonneg_iff_posSemidef.mpr (p.mono j)))
  last := by
    have : (1 : Mt r) - avg (p.q (Fin.last p.l)) • 1 = avg (1 - p.q (Fin.last p.l)) • 1 := by rw [avg_sub, avg_one hr, sub_smul, one_smul]
    rw [this]; exact PosDef.one.smul (avg_pos hr p.last)

theorem level_at {t : ℝ} (ht : 0 ≤ t) : (level hr p).at' t = avg (p.at' t) • 1 := by
  obtain ⟨j, hj⟩ := last_jump p ht
  rw [at_value (level hr p) (j := j) hj, at_value p hj]; rfl

theorem level_jump (j : ℕ) : (level hr p).jump j = avg (p.jump j) • 1 := by
  rw [Path.jump, Path.jump]
  by_cases h : j < p.l + 1
  · rw [dif_pos h, dif_pos (show j < (level hr p).l + 1 from h), inc_diff, inc_diff]
    refine Fin.cases ?_ (fun i => ?_) (⟨j, h⟩ : Fin (p.l + 1))
    · change avg (p.q 0) • (1 : Mt r) - 0 = avg (p.q 0 - 0) • 1; simp
    · change avg (p.q i.succ) • (1 : Mt r) - avg (p.q i.castSucc) • 1 = avg (p.q i.succ - p.q i.castSucc) • 1; rw [avg_sub, sub_smul]
  · rw [dif_neg h, dif_neg (show ¬ j < (level hr p).l + 1 from h)]; simp [avg]

theorem avg_sum {ι : Type*} (I : Finset ι) (R : ι → Mt r) : avg (∑ i ∈ I, R i) = ∑ i ∈ I, avg (R i) := by
  simp only [avg, trace_sum, Finset.sum_div]

theorem level_D (j : ℕ) : D (level hr p) j = avg (D p j) • 1 := by
  rw [D, D, avg_sub, avg_one hr, sub_smul, one_smul, Path.E, Path.E, avg_sum, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [level_jump, avg_smul, smul_smul]; rfl

theorem level_ld {j : ℕ} (hj : j ≤ p.l) : ld (level hr p) j = r * Real.log (avg (D p j)) := by
  rw [ld, level_D, Path.log_det_smul (avg_pos hr (D_pos p hj)) PosDef.one, det_one, Real.log_one, add_zero]

/-- The loss of log determinant on a step. -/
theorem ld_gap {j : ℕ} (hj : j ≤ p.l) : 0 ≤ ld (level hr p) j - ld p j := by
  rw [level_ld hr p hj, sub_nonneg]; exact logdet_avg hr (D_pos p hj)

/-- **The cost of the scalar path.** The matrices of the cost do not move before the step `i`. -/
theorem level_A {i : ℕ} (hi : 0 < i) (il : i ≤ p.l) {ε : ℝ} (hε : 0 < ε) (hs : ε ≤ p.tm i) (same : ∀ j < i, D p j = D p 0) :
    2 * (level hr p).A ≤ 2 * p.A + (r * avg (p.q 0) / avg (D p 0) - ((D p 0)⁻¹ * p.q 0).trace) + (ld (level hr p) 0 - ld p 0) / ε := by
  have a := A_sum (level hr p)
  have b := A_sum p
  set g : ℕ → ℝ := fun j => ld (level hr p) j - ld p j with hg
  have g0 (j) (hj : j ≤ p.l) : 0 ≤ g j := ld_gap hr p hj
  have gs (j) (hj : j < i) : g j = g 0 := by
    simp only [hg]; rw [ld, ld, ld, ld, level_D, level_D, same j hj]
  have ti : 0 < p.tm i := hε.trans_le hs
  -- the sum up to a step
  have claim (k : ℕ) (hk : i ≤ k) : k ≤ p.l → ∑ j ∈ Finset.range k, (g j - g (j + 1)) / p.tm (j + 1) + g k / p.tm k ≤ g 0 / ε := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, gs m (Nat.lt_succ_self m), ← add_div, sub_add_cancel]
      · exact div_le_div_of_nonneg_left (g0 0 (Nat.zero_le _)) hε hs
      · intro j hj
        have := Finset.mem_range.mp hj
        rw [gs j (by omega), gs (j + 1) (by omega), sub_self, zero_div]
    | succ k hk ih =>
      intro hl
      have h := ih (by omega)
      have tk : 0 < p.tm k := ti.trans_le (p.tm_mono hk)
      have : g k / p.tm (k + 1) ≤ g k / p.tm k := div_le_div_of_nonneg_left (g0 k (by omega)) tk (p.tm_mono (Nat.le_succ k))
      rw [Finset.sum_range_succ, add_assoc, ← add_div, sub_add_cancel]
      linarith
  have c := claim p.l il le_rfl
  have tl : 0 < p.tm p.l := ti.trans_le (p.tm_mono il)
  have gl : g p.l ≤ g p.l / p.tm p.l := by rw [le_div_iff₀ tl]; exact mul_le_of_le_one_right (g0 _ le_rfl) (p.tm_le_one _)
  have s : ∑ j ∈ Finset.range p.l, (g j - g (j + 1)) / p.tm (j + 1) = ∑ j ∈ Finset.range p.l, (ld (level hr p) j - ld (level hr p) (j + 1)) / p.tm (j + 1) - ∑ j ∈ Finset.range p.l, (ld p j - ld p (j + 1)) / p.tm (j + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [hg]; ring
  have c0 := avg_pos hr (D_pos p (Nat.zero_le _))
  have t : ((D (level hr p) 0)⁻¹ * (level hr p).q 0).trace = r * avg (p.q 0) / avg (D p 0) := by
    have i : (avg (D p 0) • (1 : Mt r))⁻¹ = (avg (D p 0))⁻¹ • 1 := inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ c0.ne', one_smul, mul_one])
    rw [level_D, i]
    change ((avg (D p 0))⁻¹ • (1 : Mt r) * avg (p.q 0) • 1).trace = _
    rw [smul_mul_smul_comm, mul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; ring
  have a' : 2 * (level hr p).A = r * avg (p.q 0) / avg (D p 0) + ld (level hr p) p.l + ∑ j ∈ Finset.range p.l, (ld (level hr p) j - ld (level hr p) (j + 1)) / p.tm (j + 1) := by
    rw [a, t]; rfl
  have gz : g 0 = ld (level hr p) 0 - ld p 0 := rfl
  have gll : g p.l = ld (level hr p) p.l - ld p p.l := rfl
  rw [← gz]
  linarith
end level

/-! ### The room at the start -/

/-- **The matrix of the cost at zero is not small** when the cost is not large. The time `1 / 2` is a jump time. -/
theorem room_low (p : Path r) (i : Fin (p.l + 1)) (h : p.s i = 1 / 2) : ((D p 0)⁻¹).trace ≤ 4 * p.A + 4 * r := by
  have hi : 0 < i := by
    rcases (Fin.zero_le i).eq_or_lt with q | q
    · rw [← q, p.start] at h; norm_num at h
    · exact q
  have a := join_A p i hi
  have b := A_sum (join p i hi)
  have q0 : (join p i hi).q 0 = front p i := if_pos hi
  have hi' : 0 < (i:ℕ) := Fin.lt_def.mp hi
  have d0 : D (join p i hi) 0 = D p 0 := by rw [join_D p i hi (Nat.zero_le _), if_pos hi']
  set P := join p i hi
  -- the sum is at least the first log determinant
  have s : ld P 0 ≤ ld P P.l + ∑ j ∈ Finset.range P.l, (ld P j - ld P (j + 1)) / P.tm (j + 1) := by
    have : ld P 0 - ld P P.l = ∑ j ∈ Finset.range P.l, (ld P j - ld P (j + 1)) := (Finset.sum_range_sub' (ld P) P.l).symm
    have : ∑ j ∈ Finset.range P.l, (ld P j - ld P (j + 1)) ≤ ∑ j ∈ Finset.range P.l, (ld P j - ld P (j + 1)) / P.tm (j + 1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have m : ld P (j + 1) ≤ ld P j := by
        have dp := D_pos P (show j + 1 ≤ P.l by omega)
        have ps := (P.jump_psd (j + 1)).smul (P.tm_nonneg (j + 1))
        have := logdet_rise dp ps (D_step P hj').ge
        rw [← D_step P hj'] at this
        have := trace_mul_nonneg (D_pos P hj'.le).inv.posSemidef ps
        unfold ld; linarith
      rw [le_div_iff₀ (P.resolvent.pos j hj')]
      exact mul_le_of_le_one_right (sub_nonneg.mpr m) (P.tm_le_one _)
    linarith
  rw [q0, d0] at b
  have l0 : ld P 0 = ld p 0 := by rw [ld, d0]; rfl
  rw [l0] at s
  -- the average over the first half
  have D0 := D_pos p (Nat.zero_le _)
  have f : 1 - (2:ℝ) • D p 0 ≤ front p i := by
    have e0 : D p 0 = 1 - ∑ j ∈ Finset.range (p.l + 1), (1 - p.tm j) • p.jump j := by
      rw [D, Path.E]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [if_pos le_rfl, p.tm_zero, sub_zero]
      · rw [if_neg (by omega)]
    have e1 : front p i = ∑ j ∈ Finset.range (p.l + 1), (if j < (i:ℕ) + 1 then 1 - 2 * p.tm j else 0) • p.jump j := by
      rw [front, ← Finset.sum_subset (Finset.range_mono (show (i:ℕ) + 1 ≤ p.l + 1 from i.2))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (Finset.mem_range.mp hj), h]; congr 1; ring
      · intro j _ hj; rw [if_neg (Finset.mem_range.not.mp hj), zero_smul]
    have e2 : front p i - (1 - (2:ℝ) • D p 0) = (1 - p.q (Fin.last p.l)) + ∑ j ∈ Finset.range (p.l + 1), (if j < (i:ℕ) + 1 then 0 else 2 * p.tm j - 1) • p.jump j := by
      rw [e0, e1, ← p.sum_jump]
      have q (A B C : Mt r) : A - (1 - (2:ℝ) • (1 - B)) = (1 - C) + (A - (2:ℝ) • B + C) := by module
      rw [q _ _ (∑ j ∈ Finset.range (p.l + 1), p.jump j), Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> module
    rw [← sub_nonneg, e2]
    refine add_nonneg (nonneg_iff_posSemidef.mpr p.last.posSemidef) (Finset.sum_nonneg fun j _ => smul_nonneg ?_ (nonneg_iff_posSemidef.mpr (p.jump_psd j)))
    split_ifs with c
    · exact le_rfl
    · have := p.tm_mono (show (i:ℕ) ≤ j by omega)
      rw [tm_fin, h] at this; linarith
  have iD : (D p 0)⁻¹.PosDef := D0.inv
  have dd : (D p 0)⁻¹ * D p 0 = 1 := nonsing_inv_mul _ D0.det_pos.ne'.isUnit
  have t1 := trace_mul_nonneg iD.posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr f))
  have e3 : (D p 0)⁻¹ * (front p i - (1 - (2:ℝ) • D p 0)) = (D p 0)⁻¹ * front p i - (D p 0)⁻¹ + (2:ℝ) • 1 := by
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, dd]; abel
  rw [e3, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at t1
  -- the log determinant of the inverse
  have t2 := logdet_trace (iD.smul (show (0:ℝ) < 1 / 2 by norm_num))
  have l2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have l3 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  rw [Path.log_det_smul (by norm_num) iD, l2, trace_smul, smul_eq_mul, det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv] at t2
  change r * -Real.log 2 + -ld p 0 ≤ _ at t2
  have : r * Real.log 2 ≤ r := mul_le_of_le_one_right r0 l3
  linarith
end GaussianCenters
#print axioms GaussianCenters.level_A
#print axioms GaussianCenters.room_low
