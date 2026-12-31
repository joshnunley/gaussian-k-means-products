import FiveRealize
/-! **Proposition 5, part (3)**, as a limit in probability. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gmat fill stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type} [MeasurableSpace Y]

theorem pick_square (ν : Measure Y) [IsProbabilityMeasure ν] (k : ℕ) {f : Y → ℝ} {M : ℝ} (mf : Measurable f) (hf : ∀ y, |f y| ≤ M) : MemLp (fun q : Y × (Fin p → ℝ) => pick q.2 k * f q.1) 2 (ν.prod (gauss (Fin p))) := by
  have g : MemLp (fun q : Y × (Fin p → ℝ) => pick q.2 k) 2 (ν.prod (gauss (Fin p))) := by
    by_cases hk : k < p
    · have a : MemLp (fun x : ℝ => x) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
      have b : MeasurePreserving (fun x : Fin p → ℝ => x ⟨k, hk⟩) (gauss (Fin p)) (gaussianReal 0 1) := measurePreserving_eval (fun _ : Fin p => gaussianReal 0 1) ⟨k, hk⟩
      have c := (a.comp_measurePreserving b).comp_measurePreserving (measurePreserving_snd (μ := ν) (ν := gauss (Fin p)))
      refine c.congr_norm ((pick_measurable k).comp measurable_snd).aestronglyMeasurable (Eventually.of_forall fun q => by simp [pick, hk])
    · have : (fun q : Y × (Fin p → ℝ) => pick q.2 k) = fun _ => 0 := by funext q; simp [pick, hk]
      rw [this]; exact MemLp.zero
  refine g.of_le_mul (c := M) (((pick_measurable k).comp measurable_snd).mul (mf.comp measurable_fst)).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)

theorem Nice.sq {Z : Type*} [MeasurableSpace Z] {f : Z → ℝ} (hf : Nice f) (μ : Measure Z) [IsFiniteMeasure μ] : MemLp f 2 μ := by
  obtain ⟨a, M, hM⟩ := hf
  exact MemLp.of_bound a.aestronglyMeasurable M (Eventually.of_forall hM)

theorem crowd_small {n d : ℕ → ℕ} (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) : Tendsto (fun k => √((d k : ℝ) / n k)) atTop (𝓝 0) := by
  have a : Tendsto (fun k => ((n k : ℝ) / d k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hn
  have := (Real.continuous_sqrt.tendsto 0).comp a
  rw [Real.sqrt_zero] at this
  refine this.congr fun k => ?_
  simp only [Function.comp, inv_div]

theorem rows_grow {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) : Tendsto n atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono' _ ?_ hn
  filter_upwards [hd.eventually_ge_atTop 1] with k hk
  exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk)

section calm
variable {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {β : ℝ}

/-- **All the means converge.** -/
theorem calm_limit (h : Simplex r e) (hw : Seeds ν w N L β) {v z c : ℕ → Ev r} {s : ℕ → ℝ} (hv : gram v (Finset.range p) = 1) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') {x ε₁ : ℝ} (hx : 0 < x) (hb : ∫ y, blur h σ' y ∂gau (1 : Mt r) < ε₁)
    {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) :
    ∃ G : ∀ k, Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))), (∀ k, MeasurableSet (G k)) ∧ (∀ k, ∀ q ∉ G k, Calm (p := p) h σ σ' v z c s w N ν x ε₁ q.1 q.2) ∧
      Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) (G k)) atTop (𝓝 0) := by
  set μ := ν.prod (gauss (Fin p)) with hμ
  let F1 : ℕ → ℕ → Y × (Fin p → ℝ) → ℝ := fun i j q => beat h σ v z c s w N i q * beat h σ v z c s w N j q
  let F2 : ℕ → Y × (Fin p → ℝ) → ℝ := fun k q => beat h σ v z c s w N k q * (⟪v k, win e (head v p (pick q.2))⟫ + ⟪v k, w q.1⟫)
  let F3 : Y × (Fin p → ℝ) → ℝ := fun q => blur h σ' (head v p (pick q.2))
  let F4 : ℕ → Y × (Fin p → ℝ) → ℝ := fun k q => pick q.2 k * ⟪v k, w q.1⟫
  have nb (j) : Nice (beat (p := p) h σ v z c s w N j) := (die_nice v z c s hw (fun j => peek_meas h hσ _) (fun j x => peek_norm h hσ _ x) j).1
  have n1 (i j) : Nice (F1 i j) := (nb i).mul (nb j)
  have wb (a : Ev r) (y) : |⟪a, w y⟫| ≤ ‖a‖ * β := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw.bw _) (norm_nonneg _))
  have na (k) : Nice fun q : Y × (Fin p → ℝ) => ⟪v k, win e (head v p (pick q.2))⟫ := ⟨measurable_const.inner (win_meas.comp ((head_meas v p).comp measurable_snd)), ‖v k‖, fun x => ballot_le h (v k) _⟩
  have nw (k) : Nice fun q : Y × (Fin p → ℝ) => ⟪v k, w q.1⟫ := ⟨measurable_const.inner (hw.mw.comp measurable_fst), ‖v k‖ * β, fun q => wb _ _⟩
  have n2 (k) : Nice (F2 k) := (nb k).mul ((na k).add (nw k))
  have n3 : Nice F3 := ⟨(blur_cont h hσ').measurable.comp ((head_meas v p).comp measurable_snd), 1, fun q => by have := blur_mem h hσ' (head v p (pick q.2)); rw [abs_of_nonneg this.1]; exact this.2⟩
  have m4 (k) : Measurable (F4 k) := ((pick_measurable k).comp measurable_snd).mul (measurable_const.inner (hw.mw.comp measurable_fst))
  have s4 (k) : MemLp (F4 k) 2 μ := pick_square ν k (measurable_const.inner hw.mw) (wb (v k))
  have e4 (k) : ∫ q, F4 k q ∂μ = 0 := by
    have := integral_prod_mul (μ := ν) (ν := gauss (Fin p)) (fun y => ⟪v k, w y⟫) fun x => pick x k
    rw [hw.cen, zero_mul] at this
    rw [← this]; exact integral_congr_ae (Eventually.of_forall fun q => mul_comm _ _)
  have e3 : ∫ q, F3 q ∂μ = ∫ y, blur h σ' y ∂gau (1 : Mt r) := by
    rw [hμ, integral_prod _ (n3.int _)]
    simp only [integral_const, probReal_univ, one_smul, F3]
    have := integral_map (μ := gauss (Fin p)) (pick_meas v (Finset.range p)).aemeasurable (f := blur h σ') (blur_cont h hσ').aestronglyMeasurable
    rw [pick_law v (p := p) subset_rfl, hv] at this
    exact this.symm
  set I3 := ∫ y, blur h σ' y ∂gau (1 : Mt r) with hI3
  have ng := rows_grow hd hn
  have nR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ng
  have dR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hd
  -- the two scales
  have sc1 {y : ℝ} (hy : 0 < y) : (∀ᶠ k in atTop, 0 < (n k : ℝ) * y) ∧ Tendsto (fun k => (n k : ℝ) / ((n k : ℝ) * y) ^ 2) atTop (𝓝 0) := by
    have pos : ∀ᶠ k in atTop, 0 < (n k : ℝ) := nR.eventually_gt_atTop 0
    refine ⟨pos.mono fun k hk => mul_pos hk hy, ?_⟩
    have a : Tendsto (fun k => (n k : ℝ)⁻¹ * (y ^ 2)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp nR).mul_const (y ^ 2)⁻¹
    refine a.congr' (pos.mono fun k hk => ?_)
    have := hk.ne'
    field_simp
  have sc2 : (∀ᶠ k in atTop, 0 < x * √((n k : ℝ) * d k)) ∧ Tendsto (fun k => (n k : ℝ) / (x * √((n k : ℝ) * d k)) ^ 2) atTop (𝓝 0) := by
    have pos : ∀ᶠ k in atTop, 0 < (n k : ℝ) := nR.eventually_gt_atTop 0
    have pos' : ∀ᶠ k in atTop, 0 < (d k : ℝ) := dR.eventually_gt_atTop 0
    refine ⟨(pos.and pos').mono fun k hk => mul_pos hx (Real.sqrt_pos.mpr (mul_pos hk.1 hk.2)), ?_⟩
    have a : Tendsto (fun k => (d k : ℝ)⁻¹ * (x ^ 2)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp dR).mul_const (x ^ 2)⁻¹
    refine a.congr' ((pos.and pos').mono fun k hk => ?_)
    have h1 := hk.1.ne'
    have h2 := hk.2.ne'
    change _ = (n k : ℝ) / (x * √((n k : ℝ) * d k)) ^ 2
    rw [mul_pow, Real.sq_sqrt (mul_pos hk.1 hk.2).le]
    field_simp
  have bad (F : Y × (Fin p → ℝ) → ℝ) (mF : Measurable F) (c : ℝ) (k) : MeasurableSet {q : (Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ)) | c ≤ |∑ l, F (lane p q l) - n k * ∫ y, F y ∂μ|} :=
    measurableSet_le measurable_const ((Finset.measurable_sum _ fun l _ => mF.comp ((measurable_pi_apply l).comp (lane_law ν p (n k) (d k)).measurable)).sub_const _).abs
  let A1 : ∀ k, ℕ → ℕ → Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))) := fun k i j => {q | n k * x ≤ |∑ l, F1 i j (lane p q l) - n k * ∫ y, F1 i j y ∂μ|}
  let A2 : ∀ k, ℕ → Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))) := fun k i => {q | n k * x ≤ |∑ l, F2 i (lane p q l) - n k * ∫ y, F2 i y ∂μ|}
  let A3 : ∀ k, Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))) := fun k => {q | n k * (ε₁ - I3) ≤ |∑ l, F3 (lane p q l) - n k * ∫ y, F3 y ∂μ|}
  let A4 : ∀ k, ℕ → Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))) := fun k i => {q | x * √((n k : ℝ) * d k) ≤ |∑ l, F4 i (lane p q l) - n k * ∫ y, F4 i y ∂μ|}
  let G : ∀ k, Set ((Fin (n k) → Y) × (ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ))) := fun k => (⋃ i ∈ Finset.range p, ⋃ j ∈ Finset.range p, A1 k i j) ∪ ((⋃ i ∈ Finset.range p, A2 k i) ∪ (A3 k ∪ ⋃ i ∈ Finset.range p, A4 k i))
  refine ⟨G, fun k => ?_, fun k q hq => ?_, ?_⟩
  · refine (Finset.measurableSet_biUnion _ fun i _ => Finset.measurableSet_biUnion _ fun j _ => bad _ (n1 i j).1 _ k).union ((Finset.measurableSet_biUnion _ fun i _ => bad _ (n2 i).1 _ k).union ((bad _ n3.1 _ k).union (Finset.measurableSet_biUnion _ fun i _ => bad _ (m4 i) _ k)))
  · simp only [G, mem_union, not_or, mem_iUnion, not_exists] at hq
    obtain ⟨q1, q2, q3, q4⟩ := hq
    refine ⟨fun i hi j hj => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · exact (not_le.mp (q1 i (Finset.mem_range.mpr hi) j (Finset.mem_range.mpr hj))).le
    · exact (not_le.mp (q2 i (Finset.mem_range.mpr hi))).le
    · have q3' : ¬ n k * (ε₁ - I3) ≤ |∑ l, F3 (lane p q l) - n k * ∫ y, F3 y ∂μ| := q3
      have a := (abs_lt.mp (not_le.mp q3')).2
      rw [e3] at a
      change ∑ l, F3 (lane p q l) ≤ _
      linarith
    · have q4' : ¬ x * √((n k : ℝ) * d k) ≤ |∑ l, F4 i (lane p q l) - n k * ∫ y, F4 i y ∂μ| := q4 i (Finset.mem_range.mpr hi)
      have a := (not_le.mp q4').le
      rwa [e4, mul_zero, sub_zero] at a
  · have l1 (i j) := fair_limit ν (n1 i j).1 ((n1 i j).sq μ) (d := d) (sc1 hx).1 (sc1 hx).2
    have l2 (i) := fair_limit ν (n2 i).1 ((n2 i).sq μ) (d := d) (sc1 hx).1 (sc1 hx).2
    have l3 := fair_limit ν n3.1 (n3.sq μ) (d := d) (sc1 (sub_pos.mpr hb)).1 (sc1 (sub_pos.mpr hb)).2
    have l4 (i) := fair_limit ν (m4 i) (s4 i) (d := d) sc2.1 sc2.2
    have lim : Tendsto (fun k => ∑ i ∈ Finset.range p, ∑ j ∈ Finset.range p, ((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) (A1 k i j) +
        (∑ i ∈ Finset.range p, ((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) (A2 k i) + (((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) (A3 k) +
          ∑ i ∈ Finset.range p, ((Measure.pi fun _ : Fin (n k) => ν).prod (noise (Fin (n k)) (Fin (d k)))) (A4 k i)))) atTop (𝓝 0) := by
      have t1 := tendsto_finsetSum (Finset.range p) fun i _ => tendsto_finsetSum (Finset.range p) fun j _ => l1 i j
      have t2 := tendsto_finsetSum (Finset.range p) fun i _ => l2 i
      have t4 := tendsto_finsetSum (Finset.range p) fun i _ => l4 i
      have t := t1.add (t2.add (l3.add t4))
      simp only [Finset.sum_const_zero, add_zero] at t
      exact t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun k => ?_
    refine (measure_union_le _ _).trans (add_le_add ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _)) ?_)
    refine (measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) ?_)
    exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
end calm
end GaussianCenters
#print axioms GaussianCenters.calm_limit
