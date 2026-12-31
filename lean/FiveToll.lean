import FiveFloor
/-! **The cost of a scalar path** is the integral of the reciprocal of its curve. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (at_pos at_cap at_mono)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} (hr : 0 < r) (p : Path r)

theorem max_int (u : ℝ) (a b : ℝ) : IntervalIntegrable (fun t => max u (lift p t)) volume a b := by
  have : Monotone fun t => max u (lift p t) := fun s t h => max_le_max le_rfl (lift_mono p h)
  exact this.intervalIntegrable

/-- The curve at a level which is passed at the time `t`. -/
theorem fall_at {u t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h1 : ∀ v ∈ Ico 0 t, lift p v ≤ u) (h2 : u ≤ lift p t) : fall p u = t * (1 - u) + ∫ v in t..1, (1 - lift p v) := by
  rw [fall, ← intervalIntegral.integral_add_adjacent_intervals (fall_int p u 0 t) (fall_int p u t 1)]
  congr 1
  · rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (g := fun _ => 1 - u) fun v hv => by
      simp only [max_eq_left (h1 v ⟨hv.1.le, hv.2⟩)], ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    simp; ring
  · refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le ht.2] at hv
    simp only [max_eq_right (h2.trans (lift_mono p hv.1))]

/-- The values of the path. -/
def val (j : ℕ) : ℝ := ∑ k ∈ Finset.range (j + 1), avg (p.jump k)

theorem val_fin (j : Fin (p.l + 1)) : val p j = avg (p.q j) := by rw [q_sum, avg_sum]; rfl

theorem val_mono : Monotone (val p) := monotone_nat_of_le_succ fun j => by
  rw [val, val, Finset.sum_range_succ _ (j + 1)]
  exact le_add_of_nonneg_right (avg_nonneg (nonneg_iff_posSemidef.mpr (p.jump_psd _)))

theorem lift_tm {j : ℕ} (hj : j ≤ p.l) : lift p (p.tm j) = val p j := by
  have h : p.tm j = p.s ⟨j, Nat.lt_succ_of_le hj⟩ := tm_fin p ⟨j, _⟩
  rw [lift, h, at_value p (j := ⟨j, Nat.lt_succ_of_le hj⟩) fun i => p.increasing.le_iff_le, ← val_fin]

theorem lift_before {j : ℕ} (hj : j < p.l) {t : ℝ} (h0 : 0 ≤ t) (ht : t < p.tm (j + 1)) : lift p t ≤ val p j := by
  obtain ⟨i, hi⟩ := last_jump p h0
  rw [lift, at_value p hi, ← val_fin]
  refine val_mono p (Nat.lt_succ_iff.mp ?_)
  by_contra c
  have := (hi ⟨j + 1, Nat.succ_lt_succ hj⟩).mpr (Fin.le_def.mpr (not_lt.mp c))
  rw [← tm_fin] at this
  exact absurd ht (not_lt.mpr this)

include hr in
theorem val_mem {j : ℕ} (hj : j ≤ p.l) : val p j ∈ Icc (0:ℝ) 1 := by rw [← lift_tm p hj]; exact ⟨lift_nonneg p _, lift_one hr p _⟩

include hr in
/-- The mean diagonal of the matrix of the cost. -/
theorem avg_D {j : ℕ} (hj : j ≤ p.l) : avg (D p j) = p.tm j * (1 - val p j) + ∫ v in (p.tm j)..1, (1 - lift p v) := by
  have t0 := p.tm_nonneg j
  have t1 := p.tm_le_one j
  have tr : (D p j).trace = r - p.tm j * (p.at' (p.tm j)).trace - ∫ v in (p.tm j)..1, (p.at' v).trace := by
    rw [← D_at p hj, Path.C]
    have e : ∫ v in (p.tm j)..1, (p.at' v).trace = (Matrix.of fun a b => ∫ v in (p.tm j)..1, p.at' v a b).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      exact intervalIntegral.integral_finsetSum fun a _ => entry_int p a a t0 t1 zero_le_one le_rfl
    rw [e, trace_sub, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have i : IntervalIntegrable (lift p) volume (p.tm j) 1 := (lift_mono p).intervalIntegrable
  have e2 : ∫ v in (p.tm j)..1, (p.at' v).trace = r * ∫ v in (p.tm j)..1, lift p v := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ => avg_trace hr _
  have e3 : (p.at' (p.tm j)).trace = r * val p j := by rw [avg_trace hr, ← lift_tm p hj]; rfl
  rw [avg, tr, e2, e3, intervalIntegral.integral_sub intervalIntegrable_const i, intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

include hr in
theorem fall_val {j : ℕ} (hj : j ≤ p.l) : fall p (val p j) = avg (D p j) := by
  rw [avg_D hr p hj]
  refine fall_at p ⟨p.tm_nonneg j, p.tm_le_one j⟩ (fun v hv => ?_) (lift_tm p hj).ge
  rw [← lift_tm p hj]; exact lift_mono p hv.2.le

include hr in
theorem fall_between {j : ℕ} (hj : j < p.l) {u : ℝ} (hu : u ∈ Icc (val p j) (val p (j + 1))) : fall p u = avg (D p (j + 1)) + p.tm (j + 1) * (val p (j + 1) - u) := by
  have hj' : j + 1 ≤ p.l := hj
  rw [avg_D hr p hj', fall_at p (t := p.tm (j + 1)) ⟨p.tm_nonneg _, p.tm_le_one _⟩ (fun v hv => (lift_before p hj hv.1 hv.2).trans hu.1) (by rw [lift_tm p hj']; exact hu.2)]
  ring

include hr in
theorem fall_first {u : ℝ} (hu : u ≤ val p 0) : fall p u = avg (D p 0) := by
  rw [avg_D hr p (Nat.zero_le _), p.tm_zero, fall_at p (t := 0) ⟨le_rfl, zero_le_one⟩ (fun v hv => absurd hv.2 (not_lt.mpr hv.1)) (by have := lift_tm p (Nat.zero_le _); rw [p.tm_zero] at this; rw [this]; exact hu)]
  ring

include hr in
theorem fall_pos {u : ℝ} (hu : u ≤ val p p.l) : 0 < fall p u :=
  (avg_pos hr (D_pos p le_rfl)).trans_le (by rw [← fall_val hr p le_rfl]; exact fall_anti p hu)

include hr in
theorem recip_int {u v : ℝ} (h : u ≤ v) (hv : v ≤ val p p.l) : IntervalIntegrable (fun x => (fall p x)⁻¹) volume u v :=
  ((fall_cont p).continuousOn.inv₀ fun x hx => by rw [uIcc_of_le h] at hx; exact (fall_pos hr p (hx.2.trans hv)).ne').intervalIntegrable

/-- The integral of the reciprocal of a line. -/
theorem line_int {a b c t : ℝ} (hab : a ≤ b) (hc : 0 < c) (ht : 0 < t) : ∫ x in a..b, (c + t * (b - x))⁻¹ = (Real.log (c + t * (b - a)) - Real.log c) / t := by
  have pos (x) (hx : x ∈ uIcc a b) : 0 < c + t * (b - x) := by
    rw [uIcc_of_le hab] at hx
    have := mul_nonneg ht.le (sub_nonneg.mpr hx.2); linarith
  have d (x) (hx : x ∈ uIcc a b) : HasDerivAt (fun x => -(Real.log (c + t * (b - x)) / t)) (c + t * (b - x))⁻¹ x := by
    have := ((((hasDerivAt_id x).const_sub b).const_mul t).const_add c).log (pos x hx).ne'
    refine (this.div_const t).neg.congr_deriv ?_
    have := (pos x hx).ne'
    simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ (by fun_prop) fun x hx => (pos x hx).ne'))]
  rw [sub_self, mul_zero, add_zero]; ring

include hr in
/-- **The cost of a scalar path.** -/
theorem toll (hp : Flat p) : 2 * p.A = r * (Real.log (1 - val p p.l) + ∫ u in (0:ℝ)..(val p p.l), (fall p u)⁻¹) := by
  have flat_jump (j : ℕ) : p.jump j = avg (p.jump j) • 1 := by
    rw [Path.jump]
    by_cases h : j < p.l + 1
    · rw [dif_pos h, inc_diff]
      refine Fin.cases ?_ (fun i => ?_) (⟨j, h⟩ : Fin (p.l + 1))
      · change p.q 0 - 0 = avg (p.q 0 - 0) • (1 : Mt r); rw [sub_zero]; exact hp 0
      · change p.q i.succ - p.q i.castSucc = avg (p.q i.succ - p.q i.castSucc) • (1 : Mt r); rw [avg_sub, sub_smul, ← hp, ← hp]
    · rw [dif_neg h]; simp [avg]
  have flat_D (j : ℕ) : D p j = avg (D p j) • 1 := by
    have : D p j = (1 - ∑ i ∈ Finset.range (p.l + 1), (if i ≤ j then 1 else 1 - p.tm i) * avg (p.jump i)) • (1 : Mt r) := by
      rw [D, Path.E, sub_smul, one_smul, Finset.sum_smul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [flat_jump i, smul_smul]
    rw [this, avg_smul, avg_one hr, mul_one]
  have l (j : ℕ) (hj : j ≤ p.l) : ld p j = r * Real.log (avg (D p j)) := by
    rw [ld, flat_D, Path.log_det_smul (avg_pos hr (D_pos p hj)) PosDef.one, det_one, Real.log_one, add_zero, avg_smul, avg_one hr, mul_one]
  have c0 := avg_pos hr (D_pos p (Nat.zero_le _))
  have v0 : val p 0 = avg (p.q 0) := by rw [val, zero_add, Finset.sum_range_one, jump_zero]
  have t0 : ((D p 0)⁻¹ * p.q 0).trace = r * (val p 0 / avg (D p 0)) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    conv_lhs => rw [flat_D 0, hp 0]
    rw [smul_one_inv c0.ne', smul_mul_smul_comm, mul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, v0]; ring
  have i0 : ∫ u in (0:ℝ)..(val p 0), (fall p u)⁻¹ = val p 0 / avg (D p 0) := by
    rw [intervalIntegral.integral_congr (g := fun _ => (avg (D p 0))⁻¹) fun u hu => by
      rw [uIcc_of_le (val_mem hr p (Nat.zero_le _)).1] at hu; simp only [fall_first hr p hu.2]]
    simp [div_eq_mul_inv]
  have ij (j : ℕ) (hj : j < p.l) : ∫ u in (val p j)..(val p (j + 1)), (fall p u)⁻¹ = (Real.log (avg (D p j)) - Real.log (avg (D p (j + 1)))) / p.tm (j + 1) := by
    have m := val_mono p (Nat.le_succ j)
    rw [intervalIntegral.integral_congr (g := fun u => (avg (D p (j + 1)) + p.tm (j + 1) * (val p (j + 1) - u))⁻¹) fun u hu => by
      rw [uIcc_of_le m] at hu; simp only [fall_between hr p hj hu], line_int m (avg_pos hr (D_pos p hj)) (p.resolvent.pos j hj),
      ← fall_between hr p hj ⟨le_rfl, m⟩, fall_val hr p hj.le]
  have total : ∑ j ∈ Finset.range p.l, ∫ u in (val p j)..(val p (j + 1)), (fall p u)⁻¹ = ∫ u in (val p 0)..(val p p.l), (fall p u)⁻¹ :=
    intervalIntegral.sum_integral_adjacent_intervals fun j hj => recip_int hr p (val_mono p (Nat.le_succ j)) (val_mono p hj)
  have last : avg (D p p.l) = 1 - val p p.l := by
    rw [D, avg_sub, avg_one hr, Path.E_last, avg_sum]; rfl
  rw [A_sum p, t0, l p.l le_rfl, last, ← intervalIntegral.integral_add_adjacent_intervals (recip_int hr p (val_mem hr p (Nat.zero_le _)).1 (val_mono p (Nat.zero_le _))) (recip_int hr p (val_mono p (Nat.zero_le _)) le_rfl), i0, ← total, mul_add, mul_add, Finset.mul_sum]
  have s : ∑ j ∈ Finset.range p.l, (ld p j - ld p (j + 1)) / p.tm (j + 1) = ∑ j ∈ Finset.range p.l, r * ∫ u in (val p j)..(val p (j + 1)), (fall p u)⁻¹ :=
    Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [ij j hj', l j hj'.le, l (j + 1) hj']; ring
  rw [s]; ring

include hr in
theorem val_last : val p p.l < 1 := by
  have h : avg (D p p.l) = 1 - val p p.l := by rw [D, avg_sub, avg_one hr, Path.E_last, avg_sum]; rfl
  have := avg_pos hr (D_pos p le_rfl); linarith

include hr in
theorem fall_after {u : ℝ} (h : val p p.l ≤ u) : fall p u = 1 - u := by
  have q (t : ℝ) (ht : 0 ≤ t) : lift p t ≤ u := by
    obtain ⟨i, hi⟩ := last_jump p ht
    rw [lift, at_value p hi, ← val_fin]
    exact (val_mono p (Nat.lt_succ_iff.mp i.2)).trans h
  rw [fall, intervalIntegral.integral_congr (g := fun _ => 1 - u) fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht; simp only [max_eq_left (q t ht.1)]]
  simp

include hr in
/-- **The cost of a scalar path is at least the integral of the reciprocal of its raised curve,**
up to a logarithm. -/
theorem toll_ge (hp : Flat p) {δ : ℝ} (hδ : 0 < δ) : r * ((∫ u in (0:ℝ)..1, (fall p u + δ)⁻¹) - Real.log ((1 + δ) / δ)) ≤ 2 * p.A := by
  rw [toll hr p hp]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
  set y := val p p.l
  have y0 : 0 ≤ y := (val_mem hr p le_rfl).1
  have y1 : y < 1 := val_last hr p
  have pos (u) (hu : u ≤ 1) : 0 < fall p u + δ := add_pos_of_nonneg_of_pos (fall_nonneg hr p hu) hδ
  have pos' (u : ℝ) (hu : u ≤ 1) : 0 < 1 - u + δ := by linarith
  have i1 {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable (fun u => (fall p u + δ)⁻¹) volume a b :=
    (((fall_cont p).add continuous_const).continuousOn.inv₀ fun x hx => by rw [uIcc_of_le hab] at hx; exact (pos x (hx.2.trans hb)).ne').intervalIntegrable
  have i2 {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable (fun u => (1 - u + δ)⁻¹) volume a b :=
    (ContinuousOn.inv₀ (by fun_prop) fun x hx => by rw [uIcc_of_le hab] at hx; exact (pos' x (hx.2.trans hb)).ne').intervalIntegrable
  have i3 : IntervalIntegrable (fun u => (1 - u)⁻¹) volume 0 y :=
    (ContinuousOn.inv₀ (by fun_prop) fun x hx => by rw [uIcc_of_le y0] at hx; have := hx.2; exact (by linarith : (0:ℝ) < 1 - x).ne').intervalIntegrable
  have l1 : ∫ u in (0:ℝ)..1, (1 - u + δ)⁻¹ = Real.log ((1 + δ) / δ) := by
    have := line_int (a := 0) (b := 1) zero_le_one hδ one_pos
    simp only [one_mul, sub_zero, div_one] at this
    rw [Real.log_div (by linarith) hδ.ne', add_comm 1 δ, ← this]
    exact intervalIntegral.integral_congr fun u _ => by simp only [add_comm δ]
  have l2 : ∫ u in (0:ℝ)..y, (1 - u)⁻¹ = -Real.log (1 - y) := by
    have := line_int (a := 0) (b := y) y0 (sub_pos.mpr y1) one_pos
    simp only [one_mul, sub_zero, div_one] at this
    rw [show 1 - y + y = 1 by ring, Real.log_one, zero_sub] at this
    rw [← this]
    exact intervalIntegral.integral_congr fun u _ => by congr 1; ring
  have s1 := intervalIntegral.integral_add_adjacent_intervals (i1 y0 y1.le) (i1 y1.le le_rfl)
  have s2 := intervalIntegral.integral_add_adjacent_intervals (i2 y0 y1.le) (i2 y1.le le_rfl)
  have s3 : ∫ u in y..1, (fall p u + δ)⁻¹ = ∫ u in y..1, (1 - u + δ)⁻¹ := intervalIntegral.integral_congr fun u hu => by
    rw [uIcc_of_le y1.le] at hu; simp only [fall_after hr p hu.1]
  have i4 := recip_int hr p y0 le_rfl
  have m := intervalIntegral.integral_mono_on y0 (i3.sub (i2 y0 y1.le)) (i4.sub (i1 y0 y1.le)) fun u hu => by
    have a := fall_pos hr p hu.2
    have b := fall_le p u
    have e (z : ℝ) (hz : 0 < z) : z⁻¹ - (z + δ)⁻¹ = δ * (z * (z + δ))⁻¹ := by have : 0 < z + δ := by linarith
                                                                              field_simp; ring
    rw [e _ (a.trans_le b), e _ a]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul b (by linarith) (by positivity) (a.trans_le b).le)) hδ.le
  rw [intervalIntegral.integral_sub i3 (i2 y0 y1.le), intervalIntegral.integral_sub i4 (i1 y0 y1.le), l2] at m
  linarith
end GaussianCenters
#print axioms GaussianCenters.toll_ge
