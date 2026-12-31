import FiveTrail
/-! **The regular event has probability tending to one**, for every sequence of adaptive requests. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm Frame0 stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- Exponential growth in the number of requests loses to exponential decay in the dimension. -/
theorem fade {c κ δ b : ℝ} (hc : 1 ≤ c) (hκ : c ≤ Real.exp κ) (hb : κ * δ < b) {d N : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    Tendsto (fun k => c ^ N k * Real.exp (-(b * d k))) atTop (𝓝 0) := by
  have κ0 : 0 ≤ κ := by
    have := hc.trans hκ
    rwa [Real.one_le_exp_iff] at this
  have a : Tendsto (fun k => (b - κ * δ) * (d k : ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop (sub_pos.mpr hb)
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp a)
  filter_upwards [hN] with k hk
  have : c ^ N k ≤ Real.exp (κ * (δ * d k)) := by
    refine (pow_le_pow_left₀ (by linarith) hκ _).trans ?_
    rw [← Real.exp_nat_mul, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk κ0)
  refine (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; simp only [Function.comp]; congr 1; ring

theorem half_exp : (13 / 8 : ℝ) ≤ Real.exp (1 / 2) := by
  have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 1 / 2 by norm_num)
  linarith

theorem four_le : (4:ℝ) ≤ Real.exp (3 / 2) := by
  have := pow_le_pow_left₀ (by norm_num) half_exp 3
  rw [← Real.exp_nat_mul] at this
  norm_num at this ⊢; linarith

theorem ten_le : (10:ℝ) ≤ Real.exp (5 / 2) := by
  have := pow_le_pow_left₀ (by norm_num) half_exp 5
  rw [← Real.exp_nat_mul] at this
  norm_num at this ⊢; linarith

theorem rate_up {τ : ℝ} (h0 : 0 < τ) : τ ^ 2 / 4 ≤ Access.Exposure.rate ((1 + τ) ^ 2) := by
  unfold Access.Exposure.rate
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + τ by linarith)
  rw [Real.log_pow]; push_cast; nlinarith

theorem rate_down {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : τ ^ 2 / 4 ≤ Access.Exposure.rate (1 - τ) := by
  have s := Real.hasSum_pow_div_log_of_abs_lt_one (x := τ) (by rw [abs_lt]; constructor <;> linarith)
  have := sum_le_hasSum (Finset.range 2) (fun k _ => by positivity) s
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
  unfold Access.Exposure.rate
  norm_num at this ⊢
  linarith

variable {n d N : ℕ → ℕ} (q : ∀ k, ℕ → Expose.Query (Fin (n k)) (Fin (d k)))

theorem lens_limit {δ : ℝ} (hδ : 0 < δ) (δ1 : δ ≤ 1 / 36) (hd : Tendsto d atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬ ∀ i < N k, Expose.lft (q k) ξ i ≠ 0 → |Expose.len (q k) ξ i - √(d k)| ≤ 3 * √δ * √(d k)}) atTop (𝓝 0) := by
  have s0 : 0 < √δ := Real.sqrt_pos.mpr hδ
  have s1 : √δ ≤ 1 / 6 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have s2 : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
  have lim := (fade (c := 4) (κ := 3 / 2) (δ := δ) (b := 9 / 4 * δ) (by norm_num) four_le (by linarith) hd hN).const_mul 3
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) lim
  have b := Expose.bad_len (q k) (N k) (τ := 3 * √δ) (by positivity) (by linarith)
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) b).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)))) (by positivity)) (by norm_num)
  have t2 : (3 * √δ) ^ 2 / 4 = 9 / 4 * δ := by rw [mul_pow, s2]; ring
  rw [← t2]
  refine le_min (le_min (rate_up (by positivity)) (rate_down (by positivity) (by linarith))) ?_
  nlinarith

/-- For many products only an upper bound for the shifts is needed. -/
theorem long_limit {δ : ℝ} (hd : Tendsto d atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬ ∀ i < N k, Expose.lft (q k) ξ i ≠ 0 → |Expose.len (q k) ξ i - √(d k)| ≤ 1 * √(d k)}) atTop (𝓝 0) := by
  have c0 : 0 < Access.Exposure.rate 4 := Access.Exposure.rate_pos (by norm_num) (by norm_num)
  have lim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ((tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop c0)).const_mul (δ / Access.Exposure.rate 4)
  rw [mul_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [hN] with k hk
  have sub : {ξ | ¬ ∀ i < N k, Expose.lft (q k) ξ i ≠ 0 → |Expose.len (q k) ξ i - √(d k)| ≤ 1 * √(d k)} ⊆ ⋃ i ∈ Finset.range (N k), {ξ : ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ) | 4 * Fintype.card (Fin (d k)) ≤ (ξ i).1 ⬝ᵥ (ξ i).1} := by
    intro ξ hξ
    rw [mem_ofPred_eq] at hξ
    push Not at hξ
    obtain ⟨i, hi, hl, bad⟩ := hξ
    refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    have a := Expose.len_sq (q k) ξ i hl
    have b : 0 ≤ ∑ l ∈ Finset.range i, (Expose.rgt (q k) ξ l ⬝ᵥ (ξ i).1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have c := Expose.len_nonneg (q k) ξ i
    have s := Real.sqrt_nonneg (d k : ℝ)
    have s2 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (d k))
    have f : 2 * √(d k) < Expose.len (q k) ξ i := by
      rcases lt_abs.mp bad with h | h <;> linarith
    rw [mem_ofPred_eq, Fintype.card_fin]
    nlinarith
  refine (measureReal_mono sub (h₂ := measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Real.exp (-(d k * Access.Exposure.rate 4))) fun i _ => ?_).trans ?_))
  · have := Access.Exposure.row_tail_upper (ι := Fin (n k)) (κ := Fin (d k)) i (s := 4) (by norm_num)
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) this).trans_eq ?_
    rw [Fintype.card_fin]
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Function.comp, pow_one]
    refine (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le).trans_eq ?_
    rw [mul_comm (d k : ℝ) (Access.Exposure.rate 4)]
    field_simp

/-- The tolerance for the shifts. -/
theorem shifts_limit {δ : ℝ} (hδ : 0 < δ) (hd : Tendsto d atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 6 * √δ ∧ Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬ ∀ i < N k, Expose.lft (q k) ξ i ≠ 0 → |Expose.len (q k) ξ i - √(d k)| ≤ τ * √(d k)}) atTop (𝓝 0) := by
  have s0 := Real.sqrt_nonneg δ
  by_cases c : δ ≤ 1 / 36
  · exact ⟨3 * √δ, by positivity, by linarith, lens_limit q hδ c hd hN⟩
  · have : 1 / 6 ≤ √δ := by rw [Real.le_sqrt (by norm_num) hδ.le]; linarith
    exact ⟨1, zero_le_one, by linarith, long_limit q hd hN⟩

theorem stairs_limit {δ : ℝ} (hδ : 0 < δ) (hd : Tendsto d atTop atTop) (hn : ∀ᶠ k in atTop, 0 < n k) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬ ∀ a : ℕ → ℝ, stair (Expose.lft (q k) ξ) (fun k => (ξ k).2) (N k) a ⬝ᵥ stair (Expose.lft (q k) ξ) (fun k => (ξ k).2) (N k) a ≤ 48 * δ * d k / n k * n k * ∑ i ∈ Finset.range (N k), a i ^ 2}) atTop (𝓝 0) := by
  have lim := fade (c := 10) (κ := 5 / 2) (δ := δ) (b := 3 * δ) (by norm_num) ten_le (by linarith) hd hN
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [hn, hd.eventually_gt_atTop 0] with k hk dk
  have n1 : (0:ℝ) < n k := Nat.cast_pos.mpr hk
  have d1 : (0:ℝ) < d k := Nat.cast_pos.mpr dk
  have b := Expose.bad_stair (q k) (N k) (τ := 48 * δ * d k / n k) (by positivity)
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) b).trans (le_of_eq ?_)
  congr 3
  field_simp; ring

/-- The number of rows per request diverges too. -/
theorem crowded {δ : ℝ} (hδ : 0 < δ) (hNi : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    Tendsto (fun k => (n k : ℝ) / N k) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (hn.const_mul_atTop (inv_pos.mpr hδ))
  filter_upwards [hN, hNi.eventually_gt_atTop 0] with k hk h0
  have : (0:ℝ) < N k := Nat.cast_pos.mpr h0
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (Nat.cast_nonneg _) this hk)
  rw [mul_comm δ, ← div_div, div_eq_inv_mul _ δ]

theorem loose_limit (hNi : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / N k) atTop atTop) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬Tight (N k) ξ}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => loose_tail (N k)) ((net_zero (c := 33) (b := Access.Exposure.rate (5 / 4)) (by norm_num) (Access.Exposure.rate_pos (by norm_num) (by norm_num)) hNi hn).congr fun k => ?_)
  rw [mul_comm (Access.Exposure.rate (5 / 4))]

theorem blurs_limit (h : Simplex r e) {σ ε₁ ε₂ : ℝ} (hσ : 0 < σ) (hε : 0 < ε₂) (hb : ∫ x, blur h σ x ∂gau (1 : Mt r) + 2 * ε₂ ≤ ε₁) (hNi : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / N k) atTop atTop) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | Tight (N k) ξ ∧ ∃ v : ℕ → Ev r, gram v (Finset.range (N k)) = 1 ∧ n k * ε₁ < ∑ l, blur h σ (tally v (Finset.range (N k)) ξ l)}) atTop (𝓝 0) := by
  set L : ℝ := (r + 1) * (2 / σ) with hL
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set θ := ε₂ / (2 * L + 1) with hθ
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have lim := net_zero (c := (1 + 2 * √r / θ) ^ r) (b := ε₂ ^ 2 / 2) (one_le_pow₀ (by have : 0 ≤ 2 * √(r:ℝ) / θ := by positivity
                                                                                      linarith)) (by positivity) hNi hn
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) lim
  have t := crowd_tail (n := n k) (d := d k) (blur_lip h hσ) L0 (blur_cont h hσ).measurable (blur_mem h hσ) (N k) hε θ0 (by
    rw [hθ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  rw [← pow_mul, mul_comm r]
  refine le_trans (measureReal_mono ?_ (h₂ := measure_ne_top _ _)) t
  rintro ξ ⟨ht, v, hv, big⟩
  exact ⟨ht, v, hv, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) big⟩

theorem steers_limit (h : Simplex r e) {σ ε' : ℝ} (hσ : 0 < σ) (hε : 0 < ε') (ε1 : ε' ≤ 1) {w : Ev r} (hw : ‖w‖ = 1) (hNi : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / N k) atTop atTop) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | Tight (N k) ξ ∧ ∃ v : ℕ → Ev r, gram v (Finset.range (N k)) = 1 ∧ ∃ j < N k, ∃ c : ℕ → ℝ, ∑ i ∈ Finset.range (N k), c i ^ 2 ≤ 1 ∧
      √(n k) * (√(agree (fun x => ⟪w, soft h σ x⟫) (gram v (Finset.range j))) + 2 * ε') < ∑ l, blend (Expose.lft (q k) ξ) j c l * ⟪w, soft h σ (tally v (Finset.range (N k)) ξ l)⟫}) atTop (𝓝 0) := by
  set L : ℝ := (r + 1) * (2 / σ) with hL
  have L0 : 0 ≤ L := by rw [hL]; positivity
  set θ := ε' / (1 + 3 * L) with hθ
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have c1 : 1 ≤ 1 + 2 * √(r:ℝ) / θ := by have : 0 ≤ 2 * √(r:ℝ) / θ := by positivity
                                         linarith
  have c2 : 1 ≤ 1 + 2 / θ := by have : 0 ≤ 2 / θ := by positivity
                                linarith
  have c3 : 1 ≤ 2 * ((1 + 2 * √(r:ℝ) / θ) ^ r * (1 + 2 / θ)) := by nlinarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1 (n := r)) c2]
  have lim := (net_zero (b := ε' ^ 4 / 32) c3 (by positivity) hNi hn).const_mul 2
  rw [mul_zero] at lim
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) lim
  have cs : Continuous (soft h σ) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨(r + 1) * (2 / σ), by positivity⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact soft_lip h hσ x y
  have hB : Ahead fun ξ : ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ) => Expose.lft (q k) ξ := ⟨Expose.measurable_lft (q k), fun i ξ ζ hh => Expose.lft_congr (q k) hh, Expose.frame_lft (q k)⟩
  have t := steer_tail (φ := fun x => ⟪w, soft h σ x⟫) (L := L) (fun x y => by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hw, one_mul]; exact soft_lip h hσ x y) L0 (by fun_prop) (fun x => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hw, one_mul]; exact soft_norm h hσ x) hB (N k) hε ε1 θ0 (by rw [hθ, div_mul_cancel₀ _ (by positivity)])
  refine t.trans ?_
  have p : (N k : ℝ) ≤ 2 ^ N k := by exact_mod_cast (Nat.lt_two_pow_self).le
  have E := Real.exp_pos (-(ε' ^ 4 / 32 * n k))
  calc _ ≤ 2 ^ N k * ((1 + 2 * √r / θ) ^ (N k * r) * ((1 + 2 / θ) ^ N k * (2 * Real.exp (-(ε' ^ 4 / 32 * n k))))) := mul_le_mul_of_nonneg_right p (by positivity)
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm r]; ring

/-- **The regular event.** -/
theorem regular_limit (h : Simplex r e) {W : Finset (Ev r)} (W1 : ∀ w ∈ W, ‖w‖ = 1) {σ δ ε₁ ε₂ ε' : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hε₂ : 0 < ε₂) (hb : ∫ x, blur h σ x ∂gau (1 : Mt r) + 2 * ε₂ ≤ ε₁) (hε : 0 < ε') (ε1 : ε' ≤ 1)
    (hd : Tendsto d atTop atTop) (hNi : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    ∃ τ, 0 ≤ τ ∧ τ ≤ 6 * √δ ∧ Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬Regular e h W σ δ τ ε₁ ε' (N k) (q k) ξ}) atTop (𝓝 0) := by
  have hn' := crowded hδ hNi hn hN
  obtain ⟨τ, τ0, τ1, l1⟩ := shifts_limit (n := n) q hδ hd hN
  refine ⟨τ, τ0, τ1, ?_⟩
  have n0 : ∀ᶠ k in atTop, 0 < n k := by
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    by_contra c
    have : n k = 0 := by omega
    rw [this] at hk; simp at hk
  have l4 : Tendsto (fun k => ∑ w ∈ W, (noise (Fin (n k)) (Fin (d k))).real {ξ | Tight (N k) ξ ∧ ∃ v : ℕ → Ev r, gram v (Finset.range (N k)) = 1 ∧ ∃ j < N k, ∃ c : ℕ → ℝ, ∑ i ∈ Finset.range (N k), c i ^ 2 ≤ 1 ∧
      √(n k) * (√(agree (fun x => ⟪w, soft h σ x⟫) (gram v (Finset.range j))) + 2 * ε') < ∑ l, blend (Expose.lft (q k) ξ) j c l * ⟪w, soft h σ (tally v (Finset.range (N k)) ξ l)⟫}) atTop (𝓝 0) := by
    have := tendsto_finsetSum W fun w hw => steers_limit q h hσ hε ε1 (W1 w hw) hNi hn'
    simpa using this
  have all := (((((l1).add (stairs_limit q hδ hd n0 hN)).add (loose_limit (d := d) hNi hn')).add (blurs_limit (d := d) h hσ hε₂ hb hNi hn')).add l4).add (drift_limit h d hNi hn')
  simp only [add_zero] at all
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) all
  refine le_trans (measureReal_mono ?_ (h₂ := measure_ne_top _ _)) ((measureReal_union_le _ _).trans (add_le_add_left ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans (add_le_add_left ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)) _)) (measureReal_biUnion_finset_le W _))) _))
  intro ξ bad
  by_contra c
  simp only [mem_union, not_or, mem_ofPred_eq, not_not, mem_iUnion, not_exists] at c
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := c
  refine bad ⟨g1, g2, fun v hv => ?_, fun w hw v hv j hj c hc => ?_, fun v hv => ?_⟩
  · exact not_lt.mp fun lt => g4 ⟨g3, v, hv, lt⟩
  · exact not_lt.mp fun lt => g5 w hw ⟨g3, v, hv, j, hj, c, hc, lt⟩
  · exact not_lt.mp fun lt => g6 v ⟨hv, lt⟩

/-- **Every frame found by a procedure has a faithful list.** -/
theorem faithful_limit (h : Simplex r e) {δ ε : ℝ} (hδ : 0 < δ) (δ1 : δ ≤ 4) (hε : 0 < ε) (ε1 : ε ≤ 1)
    (hd : Tendsto d atTop atTop) (hNi : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hN : ∀ᶠ k in atTop, (N k : ℝ) ≤ δ * d k) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ¬ ∀ v : ℕ → Ev r, gram v (Finset.range (N k)) = 1 → (∀ i, Expose.rgt (q k) ξ i = 0 → v i = 0) →
      Faithful e (d k) (N k) (Expose.lft (q k) ξ) (rows (q k) ξ (N k) v) v (slope e * √δ) ε}) atTop (𝓝 0) := by
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast h.pos
  have sδ0 : 0 < √δ := Real.sqrt_pos.mpr hδ
  obtain ⟨W, W1, W2, -⟩ := exists_net (E := Ev r) (R := 1) zero_le_one (show 0 < ε / 20 by positivity) (S := {w | ‖w‖ = 1}) fun x hx => le_of_eq hx
  set η := min (ε / 20) (√δ / (37 * √r)) with hη
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have η2 : η * (37 * √r) ≤ √δ := by
    have := mul_le_mul_of_nonneg_right (min_le_right (ε / 20) (√δ / (37 * √r))) (show 0 ≤ 37 * √(r:ℝ) by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  obtain ⟨σ, hσ, hb⟩ := blur_small h (show 0 < min ((ε / 20) ^ 2) (η ^ 2 / 24) by positivity)
  obtain ⟨τ, τ0, τ1, reg⟩ := regular_limit q h (W := W) W1 hσ hδ (ε₁ := η ^ 2 / 12) (ε₂ := η ^ 2 / 48) (ε' := ε / 20) (by positivity) (by linarith [hb.trans (min_le_right _ _)]) (by positivity) (by linarith) hd hNi hn hN
  have K0 : Tendsto (fun k => (r + 1) * (2 / σ) * (37 * √r) * √((d k : ℝ) / n k)) atTop (𝓝 0) := by
    have a : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hn).congr fun k => inv_div _ _
    have b := ((Real.continuous_sqrt.tendsto 0).comp a).const_mul ((r + 1) * (2 / σ) * (37 * √(r:ℝ)))
    rwa [Real.sqrt_zero, mul_zero] at b
  have K1 : ∀ᶠ k in atTop, 4 * ((r + 1) * (2 / σ) * (37 * √r) * √((d k : ℝ) / n k)) + 4 * ((r + 1) * (2 / σ) * (37 * √r) * √((d k : ℝ) / n k)) ^ 2 ≤ η ^ 2 / 2 := by
    have := (K0.const_mul 4).add ((K0.pow 2).const_mul 4)
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    exact (this.eventually (gt_mem_nhds (show 0 < η ^ 2 / 2 by positivity))).mono fun _ h => h.le
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ reg
  filter_upwards [K1, hN, hd.eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with k hk Nk dk nk
  have n0 : 0 < n k := by
    by_contra c
    have : n k = 0 := by omega
    rw [this] at nk; simp at nk
  refine measureReal_mono (fun ξ bad g => bad fun v hv hz => ?_) (measure_ne_top _ _)
  exact faithful_of h n0 dk hσ hδ δ1 τ0 τ1 hε ε1 η0 (min_le_left _ _) η2 W1 (fun w hw => by
    obtain ⟨w', a, b⟩ := W2 w hw
    exact ⟨w', a, by rwa [← dist_eq_norm]⟩) (hb.trans (min_le_left _ _)) le_rfl rfl hk Nk g hv hz
end GaussianCenters
#print axioms GaussianCenters.faithful_limit
