import FiveWidth
import PursuitCooled
/-! **Curves give paths.** The value of an admissible curve bounds the limit functional from above. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {c : ℕ → ℝ} {b : ℝ → ℝ}

/-- The points of the mesh. -/
def pt (N j : ℕ) : ℝ := j / N

theorem pt_mem {N j : ℕ} (hN : 0 < N) (h : j ≤ N) : pt N j ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold pt; positivity, by rw [pt, div_le_one (by exact_mod_cast hN)]; exact_mod_cast h⟩
theorem pt_mono (N : ℕ) : Monotone (pt N) := fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg N)
theorem pt_step (N j : ℕ) : pt N (j + 1) - pt N j = 1 / N := by unfold pt; push_cast; ring

/-- The slopes of the interpolation. -/
def rate (b : ℝ → ℝ) (N j : ℕ) : ℝ := N * (b (pt N (min j (N - 1))) - b (pt N (min j (N - 1) + 1)))

theorem rate_eq (b : ℝ → ℝ) {N j : ℕ} (h : j < N) : rate b N j = N * (b (pt N j) - b (pt N (j + 1))) := by rw [rate, min_eq_left (by omega)]

theorem rate_nonneg (hb : Adm b) {N : ℕ} (hN : 0 < N) (j : ℕ) : 0 ≤ rate b N j := by
  have h : min j (N - 1) + 1 ≤ N := by omega
  exact mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr (hb.anti (pt_mem hN (by omega)) (pt_mem hN h) (pt_mono N (Nat.le_succ _))))

theorem rate_mono (hb : Adm b) {N : ℕ} (hN : 0 < N) : Monotone (rate b N) := monotone_nat_of_le_succ fun j => by
  by_cases h : j + 1 < N
  · rw [rate_eq b (by omega), rate_eq b h]
    have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
    have a := pt_step N j
    have a' := pt_step N (j + 1)
    have l : pt N j < pt N (j + 1) := by have : (0:ℝ) < 1 / N := by positivity
                                         linarith
    have l' : pt N (j + 1) < pt N (j + 1 + 1) := by have : (0:ℝ) < 1 / N := by positivity
                                                    linarith
    have := hb.conc.slope_anti_adjacent (pt_mem hN (by omega)) (pt_mem hN (show j + 1 + 1 ≤ N by omega)) l l'
    rw [a, a', div_le_div_iff_of_pos_right (by positivity)] at this
    exact mul_le_mul_of_nonneg_left (by linarith) hN'.le
  · rw [rate, rate, min_eq_right (by omega), min_eq_right (by omega)]

/-- The scalar schedule of a curve. -/
def line (r : ℕ) (hb : Adm b) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) : Sched r where
  m := N
  a _ := (1 / (N:ℝ)) • 1
  lam := rate b N
  final := (b 1 + δ) • 1
  psd _ := PosSemidef.one.smul (by positivity)
  sum := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
  nonneg := rate_nonneg hb hN
  mono := rate_mono hb hN
  pos := PosDef.one.smul (add_pos_of_nonneg_of_pos (hb.nonneg 1 ⟨zero_le_one, le_rfl⟩) hδ)

section line
variable (hb : Adm b) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)

/-- The inverse price is at least the curve at the next point of the mesh. -/
theorem line_inv {j : ℕ} (hj : j < N) {t : ℝ} (ht : t ≤ j + 1) : (b (pt N (j + 1)) + δ) • (1 : Mt r) ≤ (line r hb hN hδ).inv t := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have e : (line r hb hN hδ).inv t = ((b 1 + δ) + ∑ i ∈ Finset.range N, rate b N i * (1 - part (t - i)) * (1 / N)) • 1 := by
    rw [Sched.inv, add_smul, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  rw [e]
  refine scalar_mono ?_
  have t1 : b (pt N (j + 1)) - b 1 = ∑ i ∈ Finset.Ico (j + 1) N, rate b N i * (1 / N) := by
    have p1 : pt N N = 1 := by rw [pt]; exact div_self N0.ne'
    rw [show b 1 = b (pt N N) by rw [p1], ← neg_sub, ← Finset.sum_Ico_sub (fun i => b (pt N i)) (show j + 1 ≤ N from hj), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [rate_eq b (Finset.mem_Ico.mp hi).2]; field_simp; ring
  have pl (x : ℝ) : part x ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have t2 : ∑ i ∈ Finset.Ico (j + 1) N, rate b N i * (1 / N) ≤ ∑ i ∈ Finset.range N, rate b N i * (1 - part (t - i)) * (1 / N) := by
    calc _ = ∑ i ∈ Finset.Ico (j + 1) N, rate b N i * (1 - part (t - i)) * (1 / N) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have : (j:ℝ) + 1 ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
          have z : part (t - i) = 0 := max_eq_left (min_le_iff.mpr (Or.inl (by linarith)))
          rw [z, sub_zero, mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun i _ _ =>
          mul_nonneg (mul_nonneg (rate_nonneg hb hN i) (sub_nonneg.mpr (pl _))) (by positivity)
  linarith

/-- The budget of the schedule. -/
theorem line_budget (hr : 0 < r) : (line r hb hN hδ).budget ≤ ∑ j ∈ Finset.range N, r / N * (b (pt N (j + 1)) + δ)⁻¹ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j < N := Finset.mem_range.mp hj
  have pos : 0 < b (pt N (j + 1)) + δ := add_pos_of_nonneg_of_pos (hb.nonneg _ (pt_mem hN hj')) hδ
  have bound (t : ℝ) (ht : t ∈ Icc (j:ℝ) (j + 1)) : ((line r hb hN hδ).price t * (line r hb hN hδ).a j).trace ≤ r / N * (b (pt N (j + 1)) + δ)⁻¹ := by
    have i := Projection.Scale.inv_mono (PosDef.one.smul pos) (line_inv (r := r) hb hN hδ hj' ht.2)
    rw [smul_one_inv pos.ne'] at i
    have := trace_mul_nonneg (nonneg_iff_posSemidef.mp (sub_nonneg.mpr i)) ((line r hb hN hδ).psd j)
    rw [Matrix.sub_mul, trace_sub] at this
    have e : ((b (pt N (j + 1)) + δ)⁻¹ • (1 : Mt r) * (line r hb hN hδ).a j).trace = r / N * (b (pt N (j + 1)) + δ)⁻¹ := by
      change ((b (pt N (j + 1)) + δ)⁻¹ • (1 : Mt r) * (1 / (N:ℝ)) • 1).trace = _
      rw [smul_mul_smul_comm, mul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; ring
    rw [e] at this
    exact sub_nonneg.mp this
  have l : (j:ℝ) ≤ j + 1 := by linarith
  by_cases i : IntervalIntegrable (fun t => ((line r hb hN hδ).price t * (line r hb hN hδ).a j).trace) volume j (j + 1)
  · have := intervalIntegral.integral_mono_on l i intervalIntegrable_const bound
    simpa using this
  · rw [intervalIntegral.integral_undef i]
    exact mul_nonneg (by positivity) (inv_nonneg.mpr pos.le)
end line
end GaussianCenters
#print axioms GaussianCenters.line_budget
