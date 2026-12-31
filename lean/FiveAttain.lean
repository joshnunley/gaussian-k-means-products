import FiveReplay
/-! **Proposition 5, part (3).** For any fixed finite list, feasible at `L`, with marks of second moment `L` available to the
procedure, its value is attained in the marked score to any fixed accuracy, in probability, with `2 p` products. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gmat fill stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type} [MeasurableSpace Y]

theorem min_scale {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) : ∃ y > 0, ∀ x ≤ y, 0 ≤ x → x * a ≤ ε := by
  refine ⟨ε / (a + 1), by positivity, fun x hx x0 => ?_⟩
  rw [le_div_iff₀ (by positivity)] at hx
  nlinarith

theorem attain_event (h : Simplex r e) {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {β : ℝ} (hw : Seeds ν w N L β) (β0 : 0 ≤ β)
    {v z : ℕ → Ev r} (vz : ∀ k, p ≤ k → v k = 0) (f : Feasible e p L v z) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ∀ n, Plan (Fin n → Y) n, ∀ {n d : ℕ → ℕ}, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → ∀ θ' > 0,
      ∃ G : ∀ k, Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))), (∀ k, MeasurableSet (G k)) ∧ Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) (G k)) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ ω : Fin (n k) → Y, ∃ (M : ℕ) (E : Set (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))), noise (Fin (n k)) (Fin (d k)) E ≤ ENNReal.ofReal θ' ∧
        ∀ ξ ∉ E, (ω, ξ) ∉ G k → ∀ X, |scored e w ω (fill (Expose.sim ((g (n k)).query (d k) ω) ξ M) X) (((g (n k)).follow p (deliver v p) (deliver_meas v p)).result (2 * p) ω (fill (Expose.sim ((g (n k)).query (d k) ω) ξ M) X)) - tale p v z| ≤ ε := by
  set V := ∑ k ∈ Finset.range p, ‖v k‖ with hV
  have V0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have S0 := slope_pos h
  have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  set A : ℝ := (8 * p + 8 : ℝ) ^ p with hA
  have A1 : 1 ≤ A := one_le_pow₀ (by linarith)
  -- the constants
  obtain ⟨t1, t10, ht1⟩ := min_scale (show 0 < ε / 8 by positivity) S0.le
  obtain ⟨t2, t20, ht2⟩ := min_scale (show 0 < ε / 8 by positivity) (show 0 ≤ 10 * β * V by positivity)
  set t := min (1 / 12) (min t1 t2) with ht
  have t0 : 0 < t := by rw [ht]; positivity
  have tt : t ≤ 1 / 12 := min_le_left _ _
  have T1 := ht1 t ((min_le_right _ _).trans (min_le_left _ _)) t0.le
  have T2 := ht2 t ((min_le_right _ _).trans (min_le_right _ _)) t0.le
  obtain ⟨x1, x10, hx1⟩ := min_scale (show (0:ℝ) < 1 / 2 by norm_num) (show 0 ≤ A * 2 by positivity)
  obtain ⟨x2, x20, hx2⟩ := min_scale (show 0 < ε / 8 by positivity) (show 0 ≤ A * 2 * (1 + β) * V by positivity)
  obtain ⟨x3, x30, hx3⟩ := min_scale (show 0 < ε / 8 by positivity) (show 0 ≤ p * 2 * (1 + V) by positivity)
  set x := min x1 (min x2 x3) with hx
  have x0 : 0 < x := by rw [hx]; positivity
  have X1 := hx1 x (min_le_left _ _) x0.le
  have X2 := hx2 x ((min_le_right _ _).trans (min_le_left _ _)) x0.le
  have X3 := hx3 x ((min_le_right _ _).trans (min_le_right _ _)) x0.le
  obtain ⟨θ, θ0, hθ⟩ := min_scale (show 0 < ε / 8 by positivity) (show 0 ≤ 2 * V by positivity)
  have Q1 := hθ θ le_rfl θ0.le
  obtain ⟨c, s, σ, hσ, i1, i2⟩ := rehearse h hw β0 f x0
  obtain ⟨σ', hσ', hb⟩ := blur_small h (show 0 < θ ^ 2 / 24 by positivity)
  have hm (j) : Measurable fun q : Y × (ℕ → ℝ) => die (soften h σ v) v z c s w N j q.1 q.2 := (told_meas v z c s hw (fun j => peek_meas h hσ _) j).2
  refine ⟨guide (soften h σ v) v z c s w N hm, fun {n d} hd hn θ' hθ' => ?_⟩
  obtain ⟨G, mG, cG, lG⟩ := calm_limit (c := c) (s := s) (z := z) h hw f.frame hσ hσ' x0 (show ∫ y, blur h σ' y ∂gau (1 : Mt r) < θ ^ 2 / 12 by have := sq_pos_of_pos θ0; linarith) hd hn
  refine ⟨G, mG, lG, ?_⟩
  -- the number of steps for the analysis
  set M : ℕ → ℕ := fun k => ⌊t ^ 2 * (d k : ℝ)⌋₊ with hM
  have Mi : Tendsto M atTop atTop := tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hd).const_mul_atTop (by positivity))
  have Mle : ∀ᶠ k in atTop, (M k : ℝ) ≤ t ^ 2 * d k := Eventually.of_forall fun k => Nat.floor_le (by positivity)
  have tq : √(t ^ 2) = t := Real.sqrt_sq t0.le
  have nt := rows_grow hd hn
  have : Nonempty Y := ν.nonempty_of_neZero
  let q : ∀ k, (Fin (n k) → Y) → ℕ → Expose.Query (Fin (n k)) (Fin (d k)) := fun k ω => (guide (soften h σ v) v z c s w N hm (n k)).query (d k) ω
  let E1 : ∀ k, (Fin (n k) → Y) → Set (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ)) := fun k ω => {ξ | ¬ ∀ i < M k, Expose.lft (q k ω) ξ i ≠ 0 → |Expose.len (q k ω) ξ i - √(d k)| ≤ 3 * t * √(d k)}
  let E2 : ∀ k, (Fin (n k) → Y) → Set (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ)) := fun k ω => {ξ | ¬ ∀ a : ℕ → ℝ, stair (Expose.lft (q k ω) ξ) (fun k => (ξ k).2) (M k) a ⬝ᵥ stair (Expose.lft (q k ω) ξ) (fun k => (ξ k).2) (M k) a ≤ 48 * t ^ 2 * d k / n k * n k * ∑ i ∈ Finset.range (M k), a i ^ 2}
  let E3 : ∀ k, (Fin (n k) → Y) → Set (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ)) := fun k ω => {ξ | ¬ ∀ v : ℕ → Ev r, gram v (Finset.range (M k)) = 1 → (∀ i, Expose.rgt (q k ω) ξ i = 0 → v i = 0) →
      Faithful e (d k) (M k) (Expose.lft (q k ω) ξ) (rows (q k ω) ξ (M k) v) v (slope e * t) 1}
  have uni := uniform_of_seq (ι := fun k => Fin (n k) → Y) (A := fun k ω => (noise (Fin (n k)) (Fin (d k))).real (E1 k ω) + ((noise (Fin (n k)) (Fin (d k))).real (E2 k ω) + (noise (Fin (n k)) (Fin (d k))).real (E3 k ω))) (fun ω => by
    have l1 := lens_limit (n := n) (d := d) (N := M) (fun k => q k (ω k)) (δ := t ^ 2) (by positivity) (by nlinarith) hd Mle
    have l2 := stairs_limit (n := n) (d := d) (N := M) (fun k => q k (ω k)) (δ := t ^ 2) (by positivity) hd (nt.eventually_gt_atTop 0) Mle
    have l3 := faithful_limit (n := n) (d := d) (N := M) (fun k => q k (ω k)) h (δ := t ^ 2) (ε := 1) (by positivity) (by nlinarith) one_pos le_rfl hd Mi hn Mle
    rw [tq] at l1 l3
    have := l1.add (l2.add l3)
    simp only [add_zero] at this
    exact this) hθ'
  have cs := crowd_small hn
  have sm : ∀ᶠ k in atTop, ∀ j ∈ Finset.range p, grip v z c ((r + 1) * (2 / σ)) j * (p * (9 * √((d k : ℝ) / n k))) ≤ 2 * x := by
    refine (Finset.eventually_all _).mpr fun j _ => ?_
    have a : Tendsto (fun k => grip v z c ((r + 1) * (2 / σ)) j * (p * (9 * √((d k : ℝ) / n k)))) atTop (𝓝 0) := by simpa using ((cs.const_mul 9).const_mul (p:ℝ)).const_mul (grip v z c ((r + 1) * (2 / σ)) j)
    exact (a.eventually_lt_const (by positivity : 0 < 2 * x)).mono fun _ => le_of_lt
  have sK : ∀ᶠ k in atTop, 6 * (θ ^ 2 / 12) + 4 * ((r + 1) * (2 / σ') * (9 * V) * √((d k : ℝ) / n k)) + 4 * ((r + 1) * (2 / σ') * (9 * V) * √((d k : ℝ) / n k)) ^ 2 ≤ θ ^ 2 := by
    have a := cs.const_mul ((r + 1) * (2 / σ') * (9 * V))
    rw [mul_zero] at a
    have b := (((a.const_mul 4).const_add (6 * (θ ^ 2 / 12))).add ((a.pow 2).const_mul 4))
    have c0 : 6 * (θ ^ 2 / 12) + 4 * 0 + 4 * 0 ^ 2 < θ ^ 2 := by have := sq_pos_of_pos θ0; linarith
    exact (b.eventually_lt_const c0).mono fun _ => le_of_lt
  filter_upwards [uni, sm, sK, nt.eventually_gt_atTop 0, hd.eventually_gt_atTop 0, Mi.eventually_ge_atTop p] with k u1 u2 u3 n0 d0 pM ω
  refine ⟨M k, E1 k ω ∪ (E2 k ω ∪ E3 k ω), ?_, fun ξ hξ hG X => ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add le_rfl (measure_union_le _ _)).trans ?_)
    rw [← ofReal_measureReal (μ := noise (Fin (n k)) (Fin (d k))) (s := E1 k ω), ← ofReal_measureReal (μ := noise (Fin (n k)) (Fin (d k))) (s := E2 k ω), ← ofReal_measureReal (μ := noise (Fin (n k)) (Fin (d k))) (s := E3 k ω),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ← ENNReal.ofReal_add measureReal_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (u1 ω)
  · simp only [mem_union, not_or] at hξ
    obtain ⟨h1, h2, h3⟩ := hξ
    have o := onstage (p := p) (h := h) hw β0 hσ hσ' n0 d0 vz f.frame hm pM t0.le tt x0.le (by linarith) θ0.le i1 (fun k hk => i2 k hk (v k)) (fun j hj => u2 j (Finset.mem_range.mpr hj)) rfl u3 (cG k _ hG) (not_not.mp h1) (not_not.mp h2) (not_not.mp h3) X
    refine o.trans ?_
    rw [← hV, ← hA, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hV]
    have e1 : slope e * t + ((A * (2 * x) + 2 * θ + (3 * t + A * (2 * x) + 7 * t) * β) * V + p * (2 * (x * (1 + V)))) = t * slope e + x * (A * 2 * (1 + β) * V) + θ * (2 * V) + t * (10 * β * V) + x * (p * 2 * (1 + V)) := by ring
    rw [e1]
    linarith

/-- **Proposition 5 (3).** -/
theorem products_attain (h : Simplex r e) {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {β : ℝ} (hw : Seeds ν w N L β)
    {v z : ℕ → Ev r} (f : Feasible e p L v z) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ∀ n d, Procedure (Fin n → Y) n d (Matrix (Fin d) (Fin r) ℝ), (∀ n d, r ≤ d → ∀ ω X, ((P n d).result (2 * p) ω X)ᵀ * (P n d).result (2 * p) ω X = 1) ∧
      ∀ {n d : ℕ → ℕ}, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop →
        Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => ν).prod (datalaw (n k) (d k))) {q | ε < |scored e w q.1 q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) - tale p v z|}) atTop (𝓝 0) := by
  have β0 : 0 ≤ β := by obtain ⟨y⟩ := ν.nonempty_of_neZero; exact (norm_nonneg _).trans (hw.bw y)
  obtain ⟨v', vz, f', tv⟩ := feasible_trim f
  rw [← tv]
  obtain ⟨g, hg⟩ := attain_event h hw β0 vz f' hε
  refine ⟨fun n d => (g n).follow p (deliver v' p) (deliver_meas v' p), fun n d hrd ω X => ?_, fun {n d} hd hn => ?_⟩
  · rw [Plan.follow_result]; exact deliver_frame hrd v' p _
  refine ENNReal.tendsto_nhds_zero.mpr fun ε' hε' => ?_
  rcases eq_or_ne ε' ⊤ with rfl | ht
  · exact Eventually.of_forall fun _ => _root_.le_top
  have h2 : 0 < ε' / 2 := ENNReal.half_pos hε'.ne'
  have h2t : ε' / 2 ≠ ⊤ := (ENNReal.half_lt_self hε'.ne' ht).ne_top
  obtain ⟨G, mG, lG, ev⟩ := hg hd hn (ε' / 2).toReal (ENNReal.toReal_pos h2.ne' h2t)
  filter_upwards [ev, ENNReal.tendsto_nhds_zero.mp lG _ h2] with k hk gk
  set P := (g (n k)).follow (d := d k) p (deliver v' p) (deliver_meas v' p) with hP
  have mS : MeasurableSet {q : (Fin (n k) → Y) × (Fin (n k) → Fin (d k) → ℝ) | ε < |scored e w q.1 q.2 (P.result (2 * p) q.1 q.2) - tale p v' z|} :=
    measurableSet_lt measurable_const ((scored_meas hw.mw (P.result_meas (2 * p) measurable_fst measurable_snd)).sub_const _).abs
  have sl (ω) : datalaw (n k) (d k) (Prod.mk ω ⁻¹' {q | ε < |scored e w q.1 q.2 (P.result (2 * p) q.1 q.2) - tale p v' z|}) ≤ ε' / 2 + noise (Fin (n k)) (Fin (d k)) (Prod.mk ω ⁻¹' G k) := by
    obtain ⟨M, E, hE, hh⟩ := hk ω
    refine (carry_le ((g (n k)).query (d k) ω) M (measurable_prodMk_left mS)).trans ?_
    refine (measure_mono (t := E ∪ Prod.mk ω ⁻¹' G k) fun ξ hξ => ?_).trans ((measure_union_le _ _).trans (add_le_add (hE.trans_eq (ENNReal.ofReal_toReal h2t)) le_rfl))
    by_contra c
    simp only [mem_union, not_or] at c
    exact hξ fun X hX => absurd (hh ξ c.1 c.2 X) (not_le.mpr hX)
  rw [Measure.prod_apply (μ := Measure.pi fun _ : Fin (n k) => ν) (ν := datalaw (n k) (d k)) mS]
  refine (lintegral_mono sl).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, ← Measure.prod_apply (mG k)]
  exact (add_le_add le_rfl gk).trans_eq (ENNReal.add_halves ε')
end GaussianCenters
#print axioms GaussianCenters.products_attain
