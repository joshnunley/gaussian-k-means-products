import FiveMeet
/-! **The limit functional at large scale** is the integral formula. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {c : ℕ → ℝ} {b : ℝ → ℝ}

theorem Cap.scale {G : Mt r → ℝ} {M : ℝ} (h : Cap G M) (a : ℝ) : Cap (fun R => a * G R) (|a| * M) := fun R h0 h1 => by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h R h0 h1) (abs_nonneg a)

theorem width_ge {G : Mt r → ℝ} {k : ℝ} (h : Curve c) (hr : 0 < r) (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) {β : ℝ} (hβ : 0 < β)
    (flat : ∀ τ > 0, ∃ p : Path r, Flat p ∧ p.A + gain (fun R => β ^ 2 * G R) p / 2 ≤ cold (fun R => β ^ 2 * G R) + τ) :
    √r * width c ≤ cold (fun R => β ^ 2 * G R) / β + (r * Real.log (1 + β ^ 2) / 2 + ser (up c) 1 / 2) / β := by
  rw [← add_div, le_div_iff₀ hβ]
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨p, hp, hA⟩ := flat τ hτ
  have w := width_path h hr p hp hG hβ (δ := (β ^ 2)⁻¹) (by positivity)
  have b0 : β ^ 2 ≠ 0 := by positivity
  have e : (1 + (β ^ 2)⁻¹) / (β ^ 2)⁻¹ = 1 + β ^ 2 := by field_simp; ring
  rw [e, mul_inv_cancel₀ b0, one_mul] at w
  rw [gain_smul] at hA
  linarith

theorem log_small (r k : ℝ) : Tendsto (fun β : ℝ => (r * Real.log (1 + β ^ 2) / 2 + k / 2) / β) atTop (𝓝 0) := by
  have l1 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have l2 : Tendsto (fun β : ℝ => β⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have up : Tendsto (fun β : ℝ => |r| / 2 * (Real.log 2 * β⁻¹ + 2 * (Real.log β / β)) + |k| / 2 * β⁻¹) atTop (𝓝 0) := by
    simpa using ((l2.const_mul (Real.log 2)).add (l1.const_mul 2)).const_mul (|r| / 2) |>.add (l2.const_mul (|k| / 2))
  refine squeeze_zero_norm' ?_ up
  filter_upwards [eventually_ge_atTop 1] with β hβ
  have b0 : 0 < β := one_pos.trans_le hβ
  have l : Real.log (1 + β ^ 2) ≤ Real.log 2 + 2 * Real.log β := by
    rw [show Real.log 2 + 2 * Real.log β = Real.log (2 * β ^ 2) by rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have l0 : 0 ≤ Real.log (1 + β ^ 2) := Real.log_nonneg (by nlinarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos b0, div_eq_mul_inv]
  have a : |r * Real.log (1 + β ^ 2) / 2 + k / 2| ≤ |r| / 2 * (Real.log 2 + 2 * Real.log β) + |k| / 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_nonneg l0, abs_two]
      have := mul_le_mul_of_nonneg_left l (abs_nonneg r); linarith
    · rw [abs_div, abs_two]
  refine (mul_le_mul_of_nonneg_right a (inv_nonneg.mpr b0.le)).trans_eq ?_
  ring

/-- The upper bound from one mesh. -/
theorem mesh_up {G : Mt r → ℝ} {k M : ℝ} (nn : ∀ i, 0 ≤ c i) (sm : Summable c) (K0 : 0 ≤ ser (up c) 1) (rise : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ 1 → ser c v - ser c u ≤ (v - u) * ser (up c) v)
    (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) (cap : Cap G M) (hb : Adm b) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, cold (fun R => β ^ 2 * G R) / β ≤ 1 / 2 * ((line r hb hN hδ).budget + stock c b N δ) + ε := by
  set K := ser (up c) 1
  set S := line r hb hN hδ with hS
  set f := b 1 + δ
  have f0 : 0 < f := add_pos_of_nonneg_of_pos (hb.nonneg 1 ⟨zero_le_one, le_rfl⟩) hδ
  set θ : ℝ → ℝ := fun x => (1 - x / 2 * f) ^ 2 with hθ
  have θc : Continuous θ := by fun_prop
  have θz : θ 0 = 1 := by simp [hθ]
  -- the finite sum
  let W (x : ℝ) : ℝ := ∑ j ∈ Finset.range N, (rate b N j + (j + 1) * x) * (ser c (θ x * pt N (j + 1)) - ser c (θ x * pt N j)) + K * f
  have small : ∀ᶠ x : ℝ in 𝓝[>] 0, x * f ≤ 1 := by
    have : Tendsto (fun x : ℝ => x * f) (𝓝[>] 0) (𝓝 (0 * f)) := Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    rw [zero_mul] at this
    exact (this.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
  have θm : ∀ᶠ x : ℝ in 𝓝[>] 0, θ x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [small, self_mem_nhdsWithin] with x hx x0
    have x0' : 0 < x := x0
    have : 0 ≤ x / 2 * f := by positivity
    exact ⟨sq_nonneg _, pow_le_one₀ (by linarith) (by linarith)⟩
  have lim1 (j : ℕ) (hj : j ≤ N) : Tendsto (fun x => ser c (θ x * pt N j)) (𝓝[>] 0) (𝓝 (ser c (pt N j))) := by
    have pj := pt_mem hN hj
    have c1 := (ser_cont nn sm) (pt N j) pj
    refine c1.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun x => θ x * pt N j) (𝓝[>] 0) (𝓝 (θ 0 * pt N j)) := Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
      rwa [θz, one_mul] at this
    · filter_upwards [θm] with x hx
      exact ⟨mul_nonneg hx.1 pj.1, mul_le_one₀ hx.2 pj.1 pj.2⟩
  have lim2 : Tendsto W (𝓝[>] 0) (𝓝 (stock c b N δ)) := by
    refine Tendsto.add_const _ (tendsto_finsetSum _ fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have a : Tendsto (fun x : ℝ => rate b N j + (j + 1) * x) (𝓝[>] 0) (𝓝 (rate b N j + (j + 1) * 0)) := Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
    rw [mul_zero, add_zero] at a
    exact a.mul ((lim1 _ hj').sub (lim1 _ hj'.le))
  have lim3 := ((S.path_cost_tendsto.add lim2).const_mul (1 / 2))
  have bound : 1 / 2 * (S.budget + stock c b N δ) < 1 / 2 * (S.budget + stock c b N δ) + ε := by linarith
  have ev := lim3.eventually (gt_mem_nhds bound)
  have ev2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x * cold (fun R => x⁻¹ ^ 2 * G R) ≤ 1 / 2 * (S.budget + stock c b N δ) + ε := by
    filter_upwards [ev, S.small_eventually, small, θm] with x h1 hx h2 h3
    have x0 := hx.pos
    refine le_trans ?_ h1.le
    have a1 := cold_le (cap.scale (x⁻¹ ^ 2)) hx.path
    have a2 := hx.path_cost
    have a3 := line_gain hb hN hδ hG hx h2
    have a4 : ser c 1 - ser c (θ x) ≤ x * (K * f) := by
      refine (rise h3.1 h3.2 le_rfl).trans ?_
      have : 1 - θ x ≤ x * f := by simp only [hθ]; nlinarith [sq_nonneg (x / 2 * f)]
      exact (mul_le_mul_of_nonneg_right this K0).trans_eq (by ring)
    rw [gain_smul] at a1
    have a5 : x * (x⁻¹ ^ 2 * gain G hx.path) ≤ W x := by
      have : x * (x⁻¹ ^ 2 * gain G hx.path) = x⁻¹ * gain G hx.path := by field_simp
      rw [this, inv_mul_le_iff₀ x0, a3]
      exact (add_le_add le_rfl a4).trans_eq (mul_add _ _ _).symm
    have a6 := mul_le_mul_of_nonneg_left a1 x0.le
    linarith
  have t := tendsto_inv_atTop_nhdsGT_zero (𝕜 := ℝ)
  filter_upwards [t.eventually ev2] with β hβ
  rw [inv_inv] at hβ
  rw [div_eq_inv_mul]; exact hβ

/-- The upper bound from one curve. -/
theorem curve_up {G : Mt r → ℝ} {k M : ℝ} (h : Curve c) (hr : 0 < r) (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) (cap : Cap G M) (hb : Good b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, cold (fun R => β ^ 2 * G R) / β ≤ 1 / 2 * (r * (∫ s in (0:ℝ)..1, (b s)⁻¹) + ∫ s in (0:ℝ)..1, ser (up (up c)) s * b s) + ε := by
  set K := ser (up c) 1
  have K0 : 0 ≤ K := ser_nonneg (up_nonneg h.nonneg) zero_le_one
  set δ := ε / (2 * (K + 1)) with hδ'
  have hδ : 0 < δ := by positivity
  have δK : δ * K ≤ ε / 2 := by
    rw [hδ', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  obtain ⟨N, hN, near⟩ := fine_mesh hb.toAdm hδ
  have s1 := stock_le h hb.toAdm hN near
  have s2 := budget_le hr hb hN hδ near
  filter_upwards [mesh_up h.nonneg h.summable K0 (fun a b c => val_rise h a b c) hG cap hb.toAdm hN hδ (show 0 < ε / 2 by positivity)] with β hβ
  linarith

/-- **The limit functional at large scale.** -/
theorem cold_width {G : Mt r → ℝ} {k M : ℝ} (h : Curve c) (hr : 0 < r) (hG : ∀ s ∈ Icc (0:ℝ) 1, G (s • 1) = ser c s + k) (cap : Cap G M)
    (flat : ∀ β > 0, ∀ τ > 0, ∃ p : Path r, Flat p ∧ p.A + gain (fun R => β ^ 2 * G R) p / 2 ≤ cold (fun R => β ^ 2 * G R) + τ) :
    Tendsto (fun β : ℝ => cold (fun R => β ^ 2 * G R) / β) atTop (𝓝 (√r * width c)) := by
  have r0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have q0 : 0 < √(r:ℝ) := Real.sqrt_pos.mpr r0
  have qq : √(r:ℝ) * √r = r := Real.mul_self_sqrt r0.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ne : (energy c '' {b | Good b}).Nonempty := ⟨_, _, const_good, rfl⟩
  have lt : sInf (energy c '' {b | Good b}) < width c + ε / (4 * √r) := by
    have : 0 < ε / (4 * √(r:ℝ)) := by positivity
    unfold width; linarith
  obtain ⟨_, ⟨b, hb, rfl⟩, hbw⟩ := exists_lt_of_csInf_lt ne lt
  have hb' := hb.scale q0
  have u := curve_up h hr hG cap hb' (show 0 < ε / 4 by positivity)
  have e : 1 / 2 * (r * (∫ s in (0:ℝ)..1, (√r * b s)⁻¹) + ∫ s in (0:ℝ)..1, ser (up (up c)) s * (√r * b s)) = √r * energy c b := by
    rw [energy, intervalIntegral.integral_add (Good.bend h hb.toAdm) hb.recip]
    have e1 : ∫ s in (0:ℝ)..1, (√r * b s)⁻¹ = (√r)⁻¹ * ∫ s in (0:ℝ)..1, (b s)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ => mul_inv _ _
    have e2 : ∫ s in (0:ℝ)..1, ser (up (up c)) s * (√r * b s) = √r * ∫ s in (0:ℝ)..1, ser (up (up c)) s * b s := by
      rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun s _ => by ring
    rw [e1, e2]
    have : (r:ℝ) * (√r)⁻¹ = √r := by rw [mul_inv_eq_iff_eq_mul₀ q0.ne', qq]
    rw [← mul_assoc, this]; ring
  rw [e] at u
  have e3 : √r * energy c b ≤ √r * width c + ε / 4 := by
    have := mul_le_mul_of_nonneg_left hbw.le q0.le
    refine this.trans_eq ?_
    field_simp
  have l := (log_small r (ser (up c) 1)).eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  filter_upwards [u, l, eventually_gt_atTop 0] with β h1 h2 h3
  have low := width_ge h hr hG h3 (flat β h3)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end GaussianCenters
#print axioms GaussianCenters.cold_width
