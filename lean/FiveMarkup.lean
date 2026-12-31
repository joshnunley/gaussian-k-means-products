import FiveReach
/-! **The effect of a linear part** on the limit functional at large scale. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {c : ℕ → ℝ} {b : ℝ → ℝ} {l : ℝ}

/-- A curve with an additional slope. -/
def slant (c : ℕ → ℝ) (l : ℝ) (i : ℕ) : ℝ := c i + if i = 1 then l else 0

theorem slant_ser (hc : Summable c) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ser (slant c l) s = ser c s + l * s := by
  have a : Summable fun i => c i * s ^ i := by
    refine Summable.of_norm_bounded hc.abs fun i => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)
  have b : HasSum (fun i => (if i = 1 then l else 0) * s ^ i) (l * s) := by
    have := hasSum_ite_eq 1 (l * s)
    refine this.congr_fun fun i => ?_
    split_ifs with h
    · rw [h, pow_one]
    · rw [zero_mul]
  rw [ser, ser]
  simp only [slant, add_mul]
  rw [a.tsum_add b.summable, b.tsum_eq]

theorem slant_up (hc : Summable (up c)) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ser (up (slant c l)) s = ser (up c) s + l := by
  have e : up (slant c l) = fun i => up c i + if i = 0 then l else 0 := by
    funext i
    simp only [up, slant, Nat.add_eq_right]
    split_ifs with h
    · rw [h]; norm_num
    · ring
  have a : Summable fun i => up c i * s ^ i := by
    refine Summable.of_norm_bounded hc.abs fun i => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 i)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hs.1 hs.2)
  have b : HasSum (fun i => (if i = 0 then l else 0) * s ^ i) l := by
    refine (hasSum_ite_eq 0 l).congr_fun fun i => ?_
    split_ifs with h
    · rw [h, pow_zero, mul_one]
    · rw [zero_mul]
  rw [e, ser, ser]
  simp only [add_mul]
  rw [a.tsum_add b.summable, b.tsum_eq]

/-- The mesh value with an additional slope. -/
theorem slant_stock (h : Curve c) {N : ℕ} (hN : 0 < N) (δ : ℝ) : stock (slant c l) b N δ = stock c b N δ + l * (b 0 + δ) := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have p1 : pt N N = 1 := by rw [pt]; exact div_self N0.ne'
  have p0 : pt N 0 = 0 := by simp [pt]
  have a : ∑ j ∈ Finset.range N, rate b N j * (ser (slant c l) (pt N (j + 1)) - ser (slant c l) (pt N j)) = ∑ j ∈ Finset.range N, rate b N j * (ser c (pt N (j + 1)) - ser c (pt N j)) + l * (b 0 - b 1) := by
    have t := Finset.sum_range_sub' (fun j => b (pt N j)) N
    rw [p1, p0] at t
    rw [← t, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have st := pt_step N j
    rw [slant_ser h.summable (pt_mem hN (Nat.succ_le_of_lt hj')), slant_ser h.summable (pt_mem hN hj'.le), rate_eq b hj']
    have : ser c (pt N (j + 1)) + l * pt N (j + 1) - (ser c (pt N j) + l * pt N j) = (ser c (pt N (j + 1)) - ser c (pt N j)) + l * (1 / N) := by rw [← st]; ring
    rw [this]
    field_simp
  rw [stock, a, slant_up h.slope ⟨zero_le_one, le_rfl⟩, stock]; ring

/-- **The upper bound with a linear part.** -/
theorem mark_up {G : Mt r → ℝ} {k M : ℝ} (h : Curve c) (hr : 0 < r) (l0 : 0 ≤ l) (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + l * s + k) (cap : Cap G M) (hb : Good b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, cold (fun R => β ^ 2 * G R) / β ≤ √r * (energy c b + l * b 0 / 2) + ε := by
  have r0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have q0 : 0 < √(r:ℝ) := Real.sqrt_pos.mpr r0
  have qq : √(r:ℝ) * √r = r := Real.mul_self_sqrt r0.le
  have hb' := hb.scale q0
  set B : ℝ → ℝ := fun s => √r * b s with hB
  set K := ser (up c) 1
  have one1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have K0 : 0 ≤ K := ser_nonneg (up_nonneg h.nonneg) zero_le_one
  set δ := ε / (2 * (K + l + 1)) with hδ'
  have hδ : 0 < δ := by positivity
  have δK : δ * (K + l) ≤ ε / 2 := by
    rw [hδ', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  obtain ⟨N, hN, near⟩ := fine_mesh hb'.toAdm hδ
  have s1 := stock_le h hb'.toAdm hN near
  have s2 := budget_le hr hb' hN hδ near
  have nn : ∀ i, 0 ≤ slant c l i := fun i => add_nonneg (h.nonneg i) (by split_ifs <;> [exact l0; exact le_rfl])
  have sm : Summable (slant c l) := h.summable.add (hasSum_ite_eq 1 l).summable
  have e1 : ser (up (slant c l)) 1 = K + l := slant_up h.slope one1
  have rise {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ 1) : ser (slant c l) v - ser (slant c l) u ≤ (v - u) * ser (up (slant c l)) v := by
    rw [slant_ser h.summable ⟨h0.trans huv, h1⟩, slant_ser h.summable ⟨h0, huv.trans h1⟩, slant_up h.slope ⟨h0.trans huv, h1⟩]
    have := val_rise h h0 huv h1
    linarith
  have hG' : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser (slant c l) s + k := fun s hs => by rw [hG s hs, slant_ser h.summable hs]
  have e : 1 / 2 * (r * (∫ s in (0:ℝ)..1, (√r * b s)⁻¹) + ∫ s in (0:ℝ)..1, ser (up (up c)) s * (√r * b s)) = √r * energy c b := by
    rw [energy, intervalIntegral.integral_add (Good.bend h hb.toAdm) hb.recip]
    have e1 : ∫ s in (0:ℝ)..1, (√r * b s)⁻¹ = (√r)⁻¹ * ∫ s in (0:ℝ)..1, (b s)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ => mul_inv _ _
    have e2 : ∫ s in (0:ℝ)..1, ser (up (up c)) s * (√r * b s) = √r * ∫ s in (0:ℝ)..1, ser (up (up c)) s * b s := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ => by ring
    rw [e1, e2]
    have : (r:ℝ) * (√r)⁻¹ = √r := by rw [mul_inv_eq_iff_eq_mul₀ q0.ne', qq]
    rw [← mul_assoc, this]; ring
  filter_upwards [mesh_up nn sm (by rw [e1]; positivity) rise hG' cap hb'.toAdm hN hδ (show 0 < ε / 4 by positivity)] with β hβ
  rw [slant_stock h hN] at hβ
  have b0 : B 0 = √r * b 0 := rfl
  have : √r * (energy c b + l * b 0 / 2) = √r * energy c b + l * B 0 / 2 := by rw [b0]; ring
  have e' : 1 / 2 * (r * (∫ s in (0:ℝ)..1, (B s)⁻¹) + ∫ s in (0:ℝ)..1, ser (up (up c)) s * B s) = √r * energy c b := e
  have p1 : 0 ≤ l * δ := by positivity
  change stock c B N δ ≤ (∫ s in (0:ℝ)..1, ser (up (up c)) s * B s) + 2 * δ * K at s1
  rw [this]
  linarith
end GaussianCenters
#print axioms GaussianCenters.mark_up
