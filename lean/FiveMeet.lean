import FiveLine
/-! **The limit functional at large scale** is the integral formula. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {c : ℕ → ℝ} {b : ℝ → ℝ}

/-- The part of the value of the mesh which comes from the second derivative. -/
def stock (c : ℕ → ℝ) (b : ℝ → ℝ) (N : ℕ) (δ : ℝ) : ℝ := ∑ j ∈ Finset.range N, rate b N j * (ser c (pt N (j + 1)) - ser c (pt N j)) + ser (up c) 1 * (b 1 + δ)

theorem slope_mono (h : Curve c) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) : ser (up c) u ≤ ser (up c) v := by
  have a := (ser_int (up_nonneg h.nonneg) h.slope h0 huv h1).2
  have b : 0 ≤ ∫ x in u..v, ser (up (up c)) x := intervalIntegral.integral_nonneg huv fun x hx => h.bend_nonneg (h0.trans hx.1)
  linarith

theorem val_rise (h : Curve c) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) : ser c v - ser c u ≤ (v - u) * ser (up c) v := by
  obtain ⟨i, e⟩ := ser_int h.nonneg h.summable h0 huv h1
  rw [← e]
  have := intervalIntegral.integral_mono_on huv i intervalIntegrable_const fun x hx => slope_mono h (h0.trans hx.1) hx.2 h1
  simpa using this

/-- Summation by parts. -/
theorem parts (B K : ℕ → ℝ) (k0 : K 0 = 0) (N : ℕ) : ∑ j ∈ Finset.range N, (B j - B (j + 1)) * K (j + 1) + K N * B N = ∑ j ∈ Finset.range N, B j * (K (j + 1) - K j) := by
  induction N with
  | zero => simp [k0]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; ring

/-- The mesh value is at most the integral when the curve moves little between the points. -/
theorem stock_le (h : Curve c) (hb : Adm b) {N : ℕ} (hN : 0 < N) {δ : ℝ} (near : ∀ j < N, b (pt N j) ≤ b (pt N (j + 1)) + δ) :
    stock c b N δ ≤ (∫ s in (0:ℝ)..1, ser (up (up c)) s * b s) + 2 * δ * ser (up c) 1 := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have p1 : pt N N = 1 := by rw [pt]; exact div_self N0.ne'
  have p0 : pt N 0 = 0 := by simp [pt]
  have s1 : ∑ j ∈ Finset.range N, rate b N j * (ser c (pt N (j + 1)) - ser c (pt N j)) ≤ ∑ j ∈ Finset.range N, (b (pt N j) - b (pt N (j + 1))) * ser (up c) (pt N (j + 1)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have v := val_rise h (pt_mem hN hj'.le).1 (pt_mono N (Nat.le_succ j)) (pt_mem hN (Nat.succ_le_of_lt hj')).2
    rw [pt_step] at v
    refine (mul_le_mul_of_nonneg_left v (rate_nonneg hb hN j)).trans_eq ?_
    rw [rate_eq b hj']; field_simp
  have s2 := parts (fun j => b (pt N j)) (fun j => ser (up c) (pt N j)) (by simp only [p0, h.slope_zero]) N
  simp only [p1] at s2
  have ii (j : ℕ) (hj : j < N) : IntervalIntegrable (fun s => ser (up (up c)) s * (b s + δ)) volume (pt N j) (pt N (j + 1)) := by
    have := (h.bend_int.mul_continuousOn (show ContinuousOn (fun s => b s + δ) (uIcc 0 1) by rw [uIcc_of_le zero_le_one]; exact hb.cont.add continuousOn_const))
    refine this.mono_set ?_
    rw [uIcc_of_le zero_le_one, uIcc_of_le (pt_mono N (Nat.le_succ j))]
    exact Icc_subset_Icc (pt_mem hN hj.le).1 (pt_mem hN hj).2
  have s3 : ∑ j ∈ Finset.range N, b (pt N j) * (ser (up c) (pt N (j + 1)) - ser (up c) (pt N j)) ≤ ∫ s in (0:ℝ)..1, ser (up (up c)) s * (b s + δ) := by
    rw [← p1, ← p0, ← intervalIntegral.sum_integral_adjacent_intervals fun j hj => ii j hj]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have m := pt_mono N (Nat.le_succ j)
    obtain ⟨i, e⟩ := ser_int (up_nonneg h.nonneg) h.slope (pt_mem hN hj'.le).1 m (pt_mem hN hj').2
    rw [← e, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on m (i.const_mul _) (ii j hj') fun s hs => ?_
    have s0 : 0 ≤ s := (pt_mem hN hj'.le).1.trans hs.1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (h.bend_nonneg s0)
    have := hb.anti ⟨s0, hs.2.trans (pt_mem hN hj').2⟩ (pt_mem hN hj') hs.2
    linarith [near j hj']
  have s4 : ∫ s in (0:ℝ)..1, ser (up (up c)) s * (b s + δ) = (∫ s in (0:ℝ)..1, ser (up (up c)) s * b s) + δ * ser (up c) 1 := by
    have a := (ser_int (up_nonneg h.nonneg) h.slope le_rfl zero_le_one le_rfl).2
    rw [h.slope_zero, sub_zero] at a
    rw [← a, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (Good.bend h hb) (h.bend_int.const_mul _)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  rw [stock]
  linarith

/-- The mesh budget is at most the integral. -/
theorem budget_le (hr : 0 < r) (hb : Good b) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (near : ∀ j < N, b (pt N j) ≤ b (pt N (j + 1)) + δ) :
    (line r hb.toAdm hN hδ).budget ≤ r * ∫ s in (0:ℝ)..1, (b s)⁻¹ := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have p1 : pt N N = 1 := by rw [pt]; exact div_self N0.ne'
  have p0 : pt N 0 = 0 := by simp [pt]
  refine (line_budget hb.toAdm hN hδ hr).trans ?_
  have ii (j : ℕ) (hj : j < N) : IntervalIntegrable (fun s => (b s)⁻¹) volume (pt N j) (pt N (j + 1)) := by
    refine hb.recip.mono_set ?_
    rw [uIcc_of_le zero_le_one, uIcc_of_le (pt_mono N (Nat.le_succ j))]
    exact Icc_subset_Icc (pt_mem hN hj.le).1 (pt_mem hN hj).2
  rw [← p1, ← p0, ← intervalIntegral.sum_integral_adjacent_intervals fun j hj => ii j hj, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have m := pt_mono N (Nat.le_succ j)
  have pj := pt_mem hN hj'
  have pi := pt_mem hN hj'.le
  have lt : pt N j < 1 := by rw [pt, div_lt_one N0]; exact_mod_cast hj'
  have k : (1 / (N:ℝ)) * (b (pt N (j + 1)) + δ)⁻¹ ≤ ∫ s in (pt N j)..(pt N (j + 1)), (b s)⁻¹ := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo m (intervalIntegrable_const (c := (b (pt N (j + 1)) + δ)⁻¹)) (ii j hj') fun s hs => by
      have s1 : s ∈ Icc (0:ℝ) 1 := ⟨pi.1.trans hs.1.le, hs.2.le.trans pj.2⟩
      refine inv_anti₀ (hb.pos s ⟨s1.1, hs.2.trans_le pj.2⟩) ?_
      exact (hb.anti pi s1 hs.1.le).trans (near j hj')
    rwa [intervalIntegral.integral_const, pt_step, smul_eq_mul] at this
  calc r / N * (b (pt N (j + 1)) + δ)⁻¹ = r * (1 / (N:ℝ) * (b (pt N (j + 1)) + δ)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k (Nat.cast_nonneg r)

/-- A mesh on which the curve moves little. -/
theorem fine_mesh (hb : Adm b) {δ : ℝ} (hδ : 0 < δ) : ∃ N, 0 < N ∧ ∀ j < N, b (pt N j) ≤ b (pt N (j + 1)) + δ := by
  have u := isCompact_Icc.uniformContinuousOn_of_continuous hb.cont
  rw [Metric.uniformContinuousOn_iff] at u
  obtain ⟨ε, hε, H⟩ := u δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have n0 : (0:ℝ) < n := (by positivity : (0:ℝ) < 1 / ε).trans hn
  have hN : 0 < n := by exact_mod_cast n0
  refine ⟨n, hN, fun j hj => ?_⟩
  have := H _ (pt_mem hN hj.le) _ (pt_mem hN hj) (by
    rw [dist_comm, Real.dist_eq, pt_step, abs_of_pos (by positivity), one_div_lt n0 hε]; exact hn)
  rw [Real.dist_eq] at this
  linarith [(abs_lt.mp this).2]

/-! ### The paths of the schedule -/
section cool
variable (hb : Adm b) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)

theorem line_gain {k x : ℝ} {G : Mt r → ℝ} (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) (hx : (line r hb hN hδ).Small x) (small : x * (b 1 + δ) ≤ 1) :
    gain G hx.path = x * (∑ j ∈ Finset.range N, (rate b N j + (j + 1) * x) * (ser c ((1 - x / 2 * (b 1 + δ)) ^ 2 * pt N (j + 1)) - ser c ((1 - x / 2 * (b 1 + δ)) ^ 2 * pt N j))) +
      (ser c 1 - ser c ((1 - x / 2 * (b 1 + δ)) ^ 2)) := by
  set θ := (1 - x / 2 * (b 1 + δ)) ^ 2 with hθ
  have f0 : 0 < b 1 + δ := add_pos_of_nonneg_of_pos (hb.nonneg 1 ⟨zero_le_one, le_rfl⟩) hδ
  have x0 := hx.pos
  have θ0 : 0 ≤ θ := sq_nonneg _
  have θ1 : θ ≤ 1 := by
    have : 0 ≤ x / 2 * (b 1 + δ) := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have a (i : ℕ) : (line r hb hN hδ).aX x i = (θ * (1 / N)) • 1 := by
    have T : (line r hb hN hδ).T x = (1 - x / 2 * (b 1 + δ)) • 1 := by
      change 1 - (x / 2) • ((b 1 + δ) • (1 : Mt r)) = _
      rw [smul_smul, sub_smul, one_smul]
    rw [Sched.aX, T]
    change (1 - x / 2 * (b 1 + δ)) • (1 : Mt r) * (1 / (N:ℝ)) • 1 * (1 - x / 2 * (b 1 + δ)) • 1 = _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, mul_one, hθ]; congr 1; ring
  have q (i : Fin (N + 1)) : hx.path.q i = (θ * pt N i) • 1 := by
    change ∑ i ∈ Finset.range (i:ℕ), (line r hb hN hδ).aX x i = _
    simp only [a]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, pt]; congr 1; ring
  have g (i : Fin (N + 1)) : G (hx.path.q i) = ser c (θ * pt N i) + k := by
    rw [q, hG]
    have := pt_mem hN (Nat.lt_succ_iff.mp i.2)
    exact ⟨mul_nonneg θ0 this.1, mul_le_one₀ θ1 this.1 this.2⟩
  have g1 : G 1 = ser c 1 + k := by have := hG 1 ⟨zero_le_one, le_rfl⟩; rwa [one_smul] at this
  have p1 : pt N N = 1 := by rw [pt]; exact div_self N0.ne'
  rw [gain_sum, g1]
  have e1 : G (hx.path.q (Fin.last hx.path.l)) = ser c θ + k := by
    have := g (Fin.last N); rw [Fin.val_last, p1, mul_one] at this; exact this
  rw [e1]
  have e2 : ∑ j : Fin (N + 1), hx.path.s j * diff (G 0) (fun i : Fin (N + 1) => G (hx.path.q i)) j = x * (∑ j ∈ Finset.range N, (rate b N j + (j + 1) * x) * (ser c (θ * pt N (j + 1)) - ser c (θ * pt N j))) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum, Finset.sum_range]
    have z : hx.path.s (0 : Fin (N + 1)) = 0 := hx.path.start
    rw [z, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have d : diff (G 0) (fun i : Fin (N + 1) => G (hx.path.q i)) j.succ = G (hx.path.q j.succ) - G (hx.path.q j.castSucc) := rfl
    have t : hx.path.s j.succ = x * (rate b N j + ((j:ℕ) + 1) * x) := rfl
    rw [d, t]
    have g2 := g j.succ
    have g3 := g j.castSucc
    rw [Fin.val_succ] at g2
    rw [Fin.val_castSucc] at g3
    rw [g2, g3]; ring
  have e3 : ∑ j, hx.path.s j * diff (G 0) (fun i => G (hx.path.q i)) j = ∑ j : Fin (N + 1), hx.path.s j * diff (G 0) (fun i : Fin (N + 1) => G (hx.path.q i)) j := rfl
  rw [e3, e2]; ring
end cool
end GaussianCenters
#print axioms GaussianCenters.line_gain
