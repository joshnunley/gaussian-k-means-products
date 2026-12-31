import Mathlib
/-! **Monotone functions with nearly the same law are close.** If the means of finitely many exponentials
of two monotone functions with values in the unit interval nearly agree, the functions are close in
mean. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GaussianCenters

/-- A ramp from zero at `i / N` to one at `(i + 1) / N`. -/
def ramp (N i : ℕ) (x : ℝ) : ℝ := max 0 (min (N * x - i) 1)

theorem ramp_cont (N i : ℕ) : Continuous (ramp N i) := by unfold ramp; fun_prop
theorem ramp_nonneg (N i : ℕ) (x : ℝ) : 0 ≤ ramp N i x := le_max_left _ _
theorem ramp_le (N i : ℕ) (x : ℝ) : ramp N i x ≤ 1 := max_le zero_le_one (min_le_right _ _)

theorem ramp_sum (N : ℕ) : ∀ (m : ℕ) (x : ℝ), 0 ≤ x → ∑ i ∈ Finset.range m, ramp N i x = min (N * x) m
  | 0, x, hx => by simp; positivity
  | m + 1, x, hx => by
    have hN : 0 ≤ (N:ℝ) * x := by positivity
    rw [Finset.sum_range_succ, ramp_sum N m x hx, ramp]
    push_cast
    rcases le_total ((N:ℝ) * x) m with h | h
    · have q : min ((N:ℝ) * x - m) 1 ≤ 0 := (min_le_left _ _).trans (by linarith)
      rw [max_eq_left q, min_eq_left h, min_eq_left (by linarith), add_zero]
    · rcases le_total ((N:ℝ) * x) (m + 1) with h' | h'
      · rw [min_eq_right h, min_eq_left h', min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right h, min_eq_right h', min_eq_right (by linarith), max_eq_right zero_le_one]

/-- The step at the foot of the ramp. -/
def foot (N i : ℕ) (x : ℝ) : ℝ := if (i:ℝ) < N * x then 1 else 0

theorem ramp_foot (N i : ℕ) (x : ℝ) : ramp N i x ≤ foot N i x := by
  unfold foot ramp
  split_ifs with h
  · exact max_le zero_le_one (min_le_right _ _)
  · exact max_le le_rfl ((min_le_left _ _).trans (by linarith [not_lt.mp h]))

theorem foot_sum (N : ℕ) (x : ℝ) (h1 : x ≤ 1) : ∑ i ∈ Finset.range N, foot N i x = ⌈(N:ℝ) * x⌉₊ := by
  have c : ⌈(N:ℝ) * x⌉₊ ≤ N := Nat.ceil_le.mpr (by have : (0:ℝ) ≤ N := Nat.cast_nonneg N; nlinarith)
  have e (i : ℕ) : foot N i x = if i < ⌈(N:ℝ) * x⌉₊ then 1 else 0 := by unfold foot; simp only [Nat.lt_ceil]
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : (Finset.range N).filter (fun i => i < ⌈(N:ℝ) * x⌉₊) = Finset.range ⌈(N:ℝ) * x⌉₊ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

section
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Two steps of monotone functions are nested. -/
theorem foot_nested {a b : ℝ → ℝ} (ha : Monotone a) (hb : Monotone b) (N i : ℕ) :
    ∫ t, |foot N i (a t) - foot N i (b t)| ∂μ = |(∫ t, foot N i (a t) ∂μ) - ∫ t, foot N i (b t) ∂μ| := by
  have up {a : ℝ → ℝ} (ha : Monotone a) : IsUpperSet {t | (i:ℝ) < N * a t} := fun s t h hs =>
    lt_of_lt_of_le hs (mul_le_mul_of_nonneg_left (ha h) (Nat.cast_nonneg N))
  have int {a : ℝ → ℝ} (ha : Monotone a) : Integrable (fun t => foot N i (a t)) μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (Eventually.of_forall fun t => ?_)
    · exact Measurable.ite (measurableSet_lt measurable_const (ha.measurable.const_mul _)) measurable_const measurable_const
    · unfold foot; split_ifs <;> simp
  have le {a b : ℝ → ℝ} (h : {t | (i:ℝ) < N * a t} ⊆ {t | (i:ℝ) < N * b t}) (t : ℝ) : foot N i (a t) ≤ foot N i (b t) := by
    unfold foot
    split_ifs with p q q
    · exact le_rfl
    · exact absurd (h p) q
    · exact zero_le_one
    · exact le_rfl
  rw [← integral_sub (int ha) (int hb)]
  rcases (up ha).total (up hb) with h | h
  · have e (t : ℝ) : |foot N i (a t) - foot N i (b t)| = -(foot N i (a t) - foot N i (b t)) := abs_of_nonpos (by linarith [le h t])
    simp only [e]
    rw [integral_neg, abs_of_nonpos (integral_nonpos fun t => by have := le h t; simp only [Pi.zero_apply]; linarith)]
  · have e (t : ℝ) : |foot N i (a t) - foot N i (b t)| = foot N i (a t) - foot N i (b t) := abs_of_nonneg (by linarith [le h t])
    simp only [e]
    rw [abs_of_nonneg (integral_nonneg fun t => by have := le h t; simp only [Pi.zero_apply]; linarith)]

/-- **Ramps decide.** -/
theorem close_of_ramps {a b : ℝ → ℝ} (ha : Monotone a) (hb : Monotone b) (a0 : ∀ t, 0 ≤ a t) (a1 : ∀ t, a t ≤ 1) (b0 : ∀ t, 0 ≤ b t) (b1 : ∀ t, b t ≤ 1)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (h : ∀ i < N, |(∫ t, ramp N i (a t) ∂μ) - ∫ t, ramp N i (b t) ∂μ| ≤ ε) :
    ∫ t, |a t - b t| ∂μ ≤ ε + 4 / N := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have mf (i : ℕ) : Measurable (foot N i) := Measurable.ite (measurableSet_lt measurable_const (measurable_id.const_mul _)) measurable_const measurable_const
  have bf (i : ℕ) (x : ℝ) : 0 ≤ foot N i x ∧ foot N i x ≤ 1 := by unfold foot; split_ifs <;> norm_num
  have iF {a : ℝ → ℝ} (ha : Monotone a) (i : ℕ) : Integrable (fun t => foot N i (a t)) μ :=
    Integrable.of_bound ((mf i).comp ha.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (bf _ _).1]; exact (bf _ _).2)
  have iR {a : ℝ → ℝ} (ha : Monotone a) (i : ℕ) : Integrable (fun t => ramp N i (a t)) μ :=
    Integrable.of_bound ((ramp_cont N i).measurable.comp ha.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le _ _ _)
  -- the excess of the steps over the ramps
  have ex {a : ℝ → ℝ} (ha : Monotone a) (a0 : ∀ t, 0 ≤ a t) (a1 : ∀ t, a t ≤ 1) : ∑ i ∈ Finset.range N, ∫ t, (foot N i (a t) - ramp N i (a t)) ∂μ ≤ 1 := by
    have iFR (i : ℕ) : Integrable (fun t => foot N i (a t) - ramp N i (a t)) μ := (iF ha i).sub (iR ha i)
    rw [← integral_finsetSum _ fun i _ => iFR i]
    have p (t : ℝ) : ∑ i ∈ Finset.range N, (foot N i (a t) - ramp N i (a t)) ≤ 1 := by
      rw [Finset.sum_sub_distrib, foot_sum N _ (a1 t), ramp_sum N N _ (a0 t), min_eq_left (by nlinarith [a1 t])]
      have := Nat.ceil_lt_add_one (mul_nonneg N0.le (a0 t)); linarith
    calc _ ≤ ∫ _, (1:ℝ) ∂μ := integral_mono (integrable_finsetSum _ fun i _ => iFR i) (integrable_const _) p
      _ = 1 := by simp
  -- one level
  have one (i : ℕ) (hi : i < N) : ∫ t, |foot N i (a t) - foot N i (b t)| ∂μ ≤ ε + (∫ t, (foot N i (a t) - ramp N i (a t)) ∂μ) + ∫ t, (foot N i (b t) - ramp N i (b t)) ∂μ := by
    rw [foot_nested ha hb, integral_sub (iF ha i) (iR ha i), integral_sub (iF hb i) (iR hb i)]
    have c := abs_le.mp (h i hi)
    have da := integral_mono (iR ha i) (iF ha i) fun t => ramp_foot N i (a t)
    have db := integral_mono (iR hb i) (iF hb i) fun t => ramp_foot N i (b t)
    rw [abs_le]; constructor <;> linarith [c.1, c.2]
  have pt (t : ℝ) : |a t - b t| ≤ (∑ i ∈ Finset.range N, |foot N i (a t) - foot N i (b t)|) / N + 2 / N := by
    have ca := Nat.le_ceil ((N:ℝ) * a t)
    have ca' := Nat.ceil_lt_add_one (mul_nonneg N0.le (a0 t))
    have cb := Nat.le_ceil ((N:ℝ) * b t)
    have cb' := Nat.ceil_lt_add_one (mul_nonneg N0.le (b0 t))
    have s : |(⌈(N:ℝ) * a t⌉₊:ℝ) - ⌈(N:ℝ) * b t⌉₊| ≤ ∑ i ∈ Finset.range N, |foot N i (a t) - foot N i (b t)| := by
      rw [← foot_sum N _ (a1 t), ← foot_sum N _ (b1 t), ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    rw [← add_div, le_div_iff₀ N0]
    have k := abs_le.mp s
    have : |a t - b t| * N = |N * a t - N * b t| := by rw [← mul_sub, abs_mul, abs_of_pos N0, mul_comm]
    rw [this, abs_le]; constructor <;> linarith [k.1, k.2]
  have iD (i : ℕ) : Integrable (fun t => |foot N i (a t) - foot N i (b t)|) μ := ((iF ha i).sub (iF hb i)).abs
  have iS : Integrable (fun t => (∑ i ∈ Finset.range N, |foot N i (a t) - foot N i (b t)|) / N + 2 / N) μ := ((integrable_finsetSum _ fun i _ => iD i).div_const _).add (integrable_const _)
  have iA : Integrable (fun t => |a t - b t|) μ := Integrable.of_bound (ha.measurable.sub hb.measurable).abs.aestronglyMeasurable 1 (Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [a0 t, a1 t, b0 t, b1 t])
  refine (integral_mono iA iS pt).trans ?_
  rw [integral_add ((integrable_finsetSum _ fun i _ => iD i).div_const _) (integrable_const _), integral_div, integral_finsetSum _ fun i _ => iD i]
  simp only [integral_const, probReal_univ, one_smul]
  have s : ∑ i ∈ Finset.range N, ∫ t, |foot N i (a t) - foot N i (b t)| ∂μ ≤ N * ε + 1 + 1 := by
    refine (Finset.sum_le_sum fun i hi => one i (Finset.mem_range.mp hi)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact add_le_add (add_le_add le_rfl (ex ha a0 a1)) (ex hb b0 b1)
  calc _ ≤ (N * ε + 1 + 1) / N + 2 / N := by gcongr
    _ = ε + 4 / N := by field_simp; ring

/-- Finitely many exponentials decide a continuous function. -/
theorem exp_decide {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : 0 < ε) : ∃ J : ℕ, ∃ θ > 0, ∀ a b : ℝ → ℝ, Measurable a → Measurable b → (∀ t, a t ∈ Icc (0:ℝ) 1) → (∀ t, b t ∈ Icc (0:ℝ) 1) →
    (∀ j ≤ J, |(∫ t, Real.exp (j * a t) ∂μ) - ∫ t, Real.exp (j * b t) ∂μ| ≤ θ) → |(∫ t, φ (a t) ∂μ) - ∫ t, φ (b t) ∂μ| ≤ ε := by
  have c : ContinuousOn (fun y => φ (Real.log y)) (Icc 1 (Real.exp 1)) :=
    hφ.comp_continuousOn (Real.continuousOn_log.mono fun y hy => (by have := hy.1; exact ne_of_gt (by linarith)))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 1 (Real.exp 1) _ c (ε / 3) (by positivity)
  set S := ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j|
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨p.natDegree, ε / (3 * (S + 1)), by positivity, fun a b ma mb ha hb h => ?_⟩
  have near {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : |p.eval (Real.exp x) - φ x| ≤ ε / 3 := by
    have := hp (Real.exp x) ⟨Real.one_le_exp hx.1, Real.exp_le_exp.mpr hx.2⟩
    rw [Real.log_exp] at this; exact this.le
  have ev (x : ℝ) : p.eval (Real.exp x) = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * Real.exp (j * x) := by
    rw [Polynomial.eval_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by rw [← Real.exp_nat_mul]
  have iE {a : ℝ → ℝ} (ma : Measurable a) (ha : ∀ t, a t ∈ Icc (0:ℝ) 1) (j : ℕ) : Integrable (fun t => Real.exp (j * a t)) μ :=
    Integrable.of_bound (ma.const_mul _).exp.aestronglyMeasurable (Real.exp j) (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg j) (ha t).2))
  have iP {a : ℝ → ℝ} (ma : Measurable a) (ha : ∀ t, a t ∈ Icc (0:ℝ) 1) : Integrable (fun t => p.eval (Real.exp (a t))) μ := by
    simp only [ev]; exact integrable_finsetSum _ fun j _ => (iE ma ha j).const_mul _
  have iφ {a : ℝ → ℝ} (ma : Measurable a) (ha : ∀ t, a t ∈ Icc (0:ℝ) 1) : Integrable (fun t => φ (a t)) μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hφ.continuousOn (s := Icc 0 1))
    exact Integrable.of_bound (hφ.measurable.comp ma).aestronglyMeasurable C (Eventually.of_forall fun t => hC _ (ha t))
  have e1 {a : ℝ → ℝ} (ma : Measurable a) (ha : ∀ t, a t ∈ Icc (0:ℝ) 1) : |(∫ t, p.eval (Real.exp (a t)) ∂μ) - ∫ t, φ (a t) ∂μ| ≤ ε / 3 := by
    rw [← integral_sub (iP ma ha) (iφ ma ha)]
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun t => p.eval (Real.exp (a t)) - φ (a t)) (C := ε / 3) (Eventually.of_forall fun t => near (ha t))
    simpa using this
  have e2 : |(∫ t, p.eval (Real.exp (a t)) ∂μ) - ∫ t, p.eval (Real.exp (b t)) ∂μ| ≤ ε / 3 := by
    simp only [ev]
    rw [integral_finsetSum _ fun j _ => (iE ma ha j).const_mul _, integral_finsetSum _ fun j _ => (iE mb hb j).const_mul _, ← Finset.sum_sub_distrib]
    simp only [integral_const_mul, ← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), |p.coeff j| * (ε / (3 * (S + 1))) := Finset.sum_le_sum fun j hj => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
      _ = S * (ε / (3 * (S + 1))) := by rw [← Finset.sum_mul]
      _ ≤ ε / 3 := by
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have a1 := abs_le.mp (e1 ma ha)
  have b1 := abs_le.mp (e1 mb hb)
  have c1 := abs_le.mp e2
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, c1.1, c1.2]

/-- **Finitely many exponentials decide a monotone function up to a small error.** -/
theorem close_of_exp {κ : ℝ} (hκ : 0 < κ) : ∃ J : ℕ, ∃ θ > 0, ∀ a b : ℝ → ℝ, Monotone a → Monotone b → (∀ t, a t ∈ Icc (0:ℝ) 1) → (∀ t, b t ∈ Icc (0:ℝ) 1) →
    (∀ j ≤ J, |(∫ t, Real.exp (j * a t) ∂μ) - ∫ t, Real.exp (j * b t) ∂μ| ≤ θ) → ∫ t, |a t - b t| ∂μ ≤ κ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (8 / κ)
  have N0 : (0:ℝ) < N := lt_trans (by positivity) hN
  choose J θ hθ H using fun i : ℕ => exp_decide (μ := μ) (ramp_cont N i) (half_pos hκ)
  have ne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr (by rintro rfl; simp at N0)
  refine ⟨(Finset.range N).sup J, (Finset.range N).inf' ne θ, (Finset.lt_inf'_iff ne).mpr fun i _ => hθ i, fun a b ma mb ha hb h => ?_⟩
  refine (close_of_ramps ma mb (fun t => (ha t).1) (fun t => (ha t).2) (fun t => (hb t).1) (fun t => (hb t).2) (Nat.cast_pos.mp N0) (ε := κ / 2) fun i hi => ?_).trans ?_
  · have q := Finset.mem_range.mpr hi
    exact H i a b ma.measurable mb.measurable ha hb fun j hj => (h j (hj.trans (Finset.le_sup q))).trans (Finset.inf'_le _ q)
  · have : 4 / (N:ℝ) < κ / 2 := by
      rw [div_lt_iff₀ hκ] at hN
      rw [div_lt_iff₀ N0]; linarith
    linarith
end
end GaussianCenters
#print axioms GaussianCenters.close_of_exp
