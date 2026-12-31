import FiveSeeds
import FiveCrown
/-! **The price of extra predictions** (inequality (12)): a finite list, feasible at `L`, has value at most `√r (E(b) + tr L · b 0 / 2)`
for each admissible curve `b`. The list is realized by products, and the marked upper bound applies to the realization. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type} [MeasurableSpace Y]

/-- The mean square of a sum over rows. -/
theorem rows_square {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {F : E → ℝ} (mF : Measurable F) (hF : MemLp F 2 μ) (m0 : ∫ y, F y ∂μ = 0) (n : ℕ) :
    Integrable (fun x : Fin n → E => (∑ l, F (x l)) ^ 2) (Measure.pi fun _ : Fin n => μ) ∧ ∫ x, (∑ l, F (x l)) ^ 2 ∂(Measure.pi fun _ : Fin n => μ) = n * ∫ y, F y ^ 2 ∂μ := by
  have m (l : Fin n) : MemLp (fun x : Fin n → E => F (x l)) 2 (Measure.pi fun _ : Fin n => μ) := hF.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) l)
  have M : MemLp (∑ l : Fin n, fun x : Fin n → E => F (x l)) 2 (Measure.pi fun _ : Fin n => μ) := memLp_finsetSum' _ fun l _ => m l
  have v : Var[∑ l : Fin n, fun x : Fin n → E => F (x l); Measure.pi fun _ : Fin n => μ] = n * Var[F; μ] := by
    have := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => F) fun _ => hF
    rw [this]; simp
  have i : ∫ x, (∑ l : Fin n, fun x : Fin n → E => F (x l)) x ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun l _ => (m l).integrable one_le_two]
    refine Finset.sum_eq_zero fun l _ => ?_
    have a := integral_map (μ := Measure.pi fun _ : Fin n => μ) (measurable_pi_apply l).aemeasurable (f := F) mF.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin n => μ) l).map_eq, m0] at a
    exact a.symm
  rw [variance_eq_sub M, i, variance_eq_sub hF, m0] at v
  constructor
  · have := M.integrable_sq
    simpa only [Finset.sum_apply] using this
  · simp only [Pi.pow_apply, Finset.sum_apply] at v
    linarith

theorem entry_square (ν : Measure Y) [IsProbabilityMeasure ν] (i : Fin r) : Integrable (fun q : Y × (Fin r → ℝ) => q.2 i ^ 2) (ν.prod (gauss (Fin r))) := by
  have b := (pick_square (p := r) ν i.1 (f := fun _ => 1) (M := 1) measurable_const fun _ => by simp).integrable_sq
  refine b.congr (Eventually.of_forall fun q => ?_)
  simp [pick]

theorem vector_square (ν : Measure Y) [IsProbabilityMeasure ν] : MemLp (fun q : Y × (Fin r → ℝ) => (toLp 2 q.2 : Ev r)) 2 (ν.prod (gauss (Fin r))) := by
  have m : Measurable fun q : Y × (Fin r → ℝ) => (toLp 2 q.2 : Ev r) := (PiLp.continuous_toLp 2 _).measurable.comp measurable_snd
  have s : Integrable (fun q : Y × (Fin r → ℝ) => ∑ i, q.2 i ^ 2) (ν.prod (gauss (Fin r))) := integrable_finsetSum _ fun i _ => entry_square ν i
  exact (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr (s.congr (Eventually.of_forall fun q => (EuclideanSpace.real_norm_sq_eq (toLp 2 q.2 : Ev r)).symm))

theorem norm_square (ν : Measure Y) [IsProbabilityMeasure ν] : MemLp (fun q : Y × (Fin r → ℝ) => 1 + ‖(toLp 2 q.2 : Ev r)‖) 2 (ν.prod (gauss (Fin r))) := by
  have a := (vector_square (r := r) ν).norm
  have b : MemLp (fun _ : Y × (Fin r → ℝ) => (1:ℝ)) 2 (ν.prod (gauss (Fin r))) := memLp_const 1
  exact b.add a

theorem loose_square (ν : Measure Y) [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C : ℝ} (hF : Loose C F) : MemLp (fun q : Y × (Fin r → ℝ) => F q.1 q.2) 2 (ν.prod (gauss (Fin r))) := by
  have mF : Measurable fun q : Y × (Fin r → ℝ) => F q.1 q.2 := hF.meas
  have bd : ∀ᵐ q ∂ν.prod (gauss (Fin r)), ‖F q.1 q.2‖ ≤ C * ‖1 + ‖(toLp 2 q.2 : Ev r)‖‖ := Eventually.of_forall fun q => by
    have a := hF.le q.1 q.2
    have b : ‖1 + ‖(toLp 2 q.2 : Ev r)‖‖ = 1 + ‖(toLp 2 q.2 : Ev r)‖ := by rw [Real.norm_eq_abs]; exact abs_of_nonneg (by positivity)
    rw [b]; exact a
  exact (norm_square (r := r) ν).of_le_mul mF.aestronglyMeasurable bd

/-- The mean square of the score at one frame. -/
theorem score_square (ν : Measure Y) [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C : ℝ} (hF : Loose C F) (m0 : ∫ q : Y × (Fin r → ℝ), F q.1 q.2 ∂ν.prod (gauss (Fin r)) = 0) {n d : ℕ} (n0 : 0 < n) (d0 : 0 < d) (hd : r ≤ d) (u : St d (Fin r)) :
    Integrable (fun z => score F z u ^ 2) (rowlaw ν n d) ∧ ∫ z, score F z u ^ 2 ∂rowlaw ν n d = (∫ q : Y × (Fin r → ℝ), F q.1 q.2 ^ 2 ∂ν.prod (gauss (Fin r))) / d := by
  have lw : MeasurePreserving (fun p : Y × (Fin d → ℝ) => (p.1, (fr u)ᵀ *ᵥ p.2)) (ν.prod (gauss (Fin d))) (ν.prod (gauss (Fin r))) := (MeasurePreserving.id ν).prod (frame_gauss hd u.2)
  have s1 := (loose_square ν hF).comp_measurePreserving lw
  have mf : Measurable fun q : Y × (Fin r → ℝ) => F q.1 q.2 := hF.meas
  have tr (g : Y × (Fin r → ℝ) → ℝ) (mg : Measurable g) : ∫ p, g (p.1, (fr u)ᵀ *ᵥ p.2) ∂ν.prod (gauss (Fin d)) = ∫ q, g q ∂ν.prod (gauss (Fin r)) := by
    have := integral_map (μ := ν.prod (gauss (Fin d))) lw.measurable.aemeasurable (f := g) mg.aestronglyMeasurable
    rw [lw.map_eq] at this; exact this.symm
  obtain ⟨a, b⟩ := rows_square (ν.prod (gauss (Fin d))) (F := fun p => rowval F p u) (mf.comp lw.measurable) s1 ((tr _ mf).trans m0) n
  have e1 (z : Fin n → Y × (Fin d → ℝ)) : score F z u ^ 2 = ((n:ℝ) * d)⁻¹ * (∑ l, rowval F (z l) u) ^ 2 := by
    rw [score, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  simp only [e1]
  refine ⟨a.const_mul _, ?_⟩
  rw [integral_const_mul, b]
  have c := tr (fun q => F q.1 q.2 ^ 2) (mf.pow_const 2)
  change ((n:ℝ) * d)⁻¹ * (n * ∫ p : Y × (Fin d → ℝ), F p.1 ((fr u)ᵀ *ᵥ p.2) ^ 2 ∂ν.prod (gauss (Fin d))) = _
  rw [c]
  have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n0.ne'
  have : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d0.ne'
  field_simp

theorem mark_trace {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {β : ℝ} (hw : Seeds ν w N L β) : ∫ y, ‖w y‖ ^ 2 ∂ν = trace L := by
  have b (a : Ev r) : Integrable (fun y => ⟪a, w y⟫ * ⟪a, w y⟫) ν := by
    refine Integrable.of_bound ((measurable_const.inner hw.mw).mul (measurable_const.inner hw.mw)).aestronglyMeasurable (‖a‖ * β * (‖a‖ * β)) (Eventually.of_forall fun y => ?_)
    have k : ‖⟪a, w y⟫‖ ≤ ‖a‖ * β := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw.bw _) (norm_nonneg _))
    rw [norm_mul]; exact mul_le_mul k k (norm_nonneg _) ((norm_nonneg _).trans k)
  have e1 (y) : ‖w y‖ ^ 2 = ∑ i, ⟪EuclideanSpace.single i (1:ℝ), w y⟫ * ⟪EuclideanSpace.single i (1:ℝ), w y⟫ := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by simp [EuclideanSpace.inner_single_left, sq]
  simp only [e1]
  rw [integral_finsetSum _ fun i _ => b _, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw.cov]
  simp

theorem Loose.slice {F : Y → (Fin r → ℝ) → ℝ} {C : ℝ} (hF : Loose C F) (y : Y) : Measurable (F y) :=
  Measurable.comp (g := Function.uncurry F) hF.meas (measurable_prodMk_left (x := y))

theorem crest_center (h : Simplex r e) {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {C : ℝ} (lo : Loose C (tag (crest e) w)) : ∫ q : Y × (Fin r → ℝ), tag (crest e) w q.1 q.2 ∂ν.prod (gauss (Fin r)) = 0 := by
  rw [integral_prod _ ((loose_square ν lo).integrable one_le_two)]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  have a := gau_gauss (lo.slice y)
  have b := tag_mean (w := w) (crest_lip h).mild (crest_mean h) y
  exact a.symm.trans b

/-- The mean of the largest score is at least a value which is reached outside of a small event. -/
theorem lower_mean {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C L : ℝ} [Nonempty Y] (lo : Loose C F) (li : ∀ y, Lip L (onScores F y)) (m0 : ∫ q : Y × (Fin r → ℝ), F q.1 q.2 ∂ν.prod (gauss (Fin r)) = 0)
    {n d : ℕ} (n0 : 0 < n) (d0 : 0 < d) (hd : r ≤ d) (u₀ : St d (Fin r)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ζ : Ω → Fin n → Y × (Fin d → ℝ)} (hζ : MeasurePreserving ζ μ (rowlaw ν n d)) {A : Set Ω} (mA : MeasurableSet A)
    {T ε : ℝ} (hε : 0 < ε) (hA : ∀ q ∉ A, T - ε ≤ peak F (ζ q)) :
    (T - ε) - (|T| + ε) * μ.real A - (ε + (∫ q : Y × (Fin r → ℝ), F q.1 q.2 ^ 2 ∂ν.prod (gauss (Fin r))) / d / ε) / 2 ≤ ∫ z, peak F z ∂rowlaw ν n d := by
  have : Nonempty (St d (Fin r)) := ⟨u₀⟩
  obtain ⟨q1, q2⟩ := score_square ν lo m0 n0 d0 hd u₀
  have pint := peak_int (ν := ν) (n := n) (d := d) lo li
  have pm := peak_meas (n := n) (d := d) lo li
  have sint : Integrable (fun z => (ε + score F z u₀ ^ 2 / ε) / 2) (rowlaw ν n d) := ((integrable_const ε).add (q1.div_const ε)).div_const 2
  have pw (q) : (T - ε) - (|T| + ε) * A.indicator (fun _ => 1) q - (ε + score F (ζ q) u₀ ^ 2 / ε) / 2 ≤ peak F (ζ q) := by
    have g : 0 ≤ (ε + score F (ζ q) u₀ ^ 2 / ε) / 2 := by positivity
    by_cases hq : q ∈ A
    · rw [indicator_of_mem hq, mul_one]
      have a := score_le_peak lo (ζ q) u₀
      have b : -score F (ζ q) u₀ ≤ (ε + score F (ζ q) u₀ ^ 2 / ε) / 2 := by
        rw [le_div_iff₀ two_pos, ← sub_nonneg]
        have : ε + score F (ζ q) u₀ ^ 2 / ε - -score F (ζ q) u₀ * 2 = (ε + score F (ζ q) u₀) ^ 2 / ε := by field_simp; ring
        rw [this]; positivity
      linarith [le_abs_self T]
    · rw [indicator_of_notMem hq, mul_zero, sub_zero]
      linarith [hA q hq]
  have i1 : Integrable (fun q => (|T| + ε) * A.indicator (fun _ => (1:ℝ)) q) μ := ((integrable_const (1:ℝ)).indicator mA).const_mul _
  have i2 : Integrable (fun q => (ε + score F (ζ q) u₀ ^ 2 / ε) / 2) μ := hζ.integrable_comp_of_integrable sint
  have i3 : Integrable (fun q => peak F (ζ q)) μ := hζ.integrable_comp_of_integrable pint
  have i0 : Integrable (fun _ : Ω => T - ε) μ := integrable_const _
  have all := integral_mono ((i0.sub i1).sub i2) i3 pw
  have t2 : ∫ q, (ε + score F (ζ q) u₀ ^ 2 / ε) / 2 ∂μ = (ε + (∫ q : Y × (Fin r → ℝ), F q.1 q.2 ^ 2 ∂ν.prod (gauss (Fin r))) / d / ε) / 2 := by
    have im := integral_map (μ := μ) hζ.measurable.aemeasurable (f := fun z => (ε + score F z u₀ ^ 2 / ε) / 2) (by rw [hζ.map_eq]; exact sint.aestronglyMeasurable)
    rw [hζ.map_eq] at im
    rw [← im, integral_div, integral_add (integrable_const ε) (q1.div_const ε), integral_div, q2]
    simp
  have t3 : ∫ q, peak F (ζ q) ∂μ = ∫ z, peak F z ∂rowlaw ν n d := by
    have im := integral_map (μ := μ) hζ.measurable.aemeasurable (f := peak F) pm.aestronglyMeasurable
    rw [hζ.map_eq] at im
    exact im.symm
  have t1 : ∫ q, (|T| + ε) * A.indicator (fun _ => (1:ℝ)) q ∂μ = (|T| + ε) * μ.real A := by
    rw [integral_const_mul, integral_indicator_const _ mA, smul_eq_mul, mul_one]
  rw [t3] at all
  refine le_trans (le_of_eq ?_) all
  have s1 := integral_sub (i0.sub i1) i2
  have s2 := integral_sub i0 i1
  simp only [Pi.sub_apply] at s1 s2 ⊢
  rw [s1, s2, t1, t2, integral_const, probReal_univ, one_smul]

theorem scored_score {w : Y → Ev r} {n d : ℕ} (ω : Fin n → Y) (X : Fin n → Fin d → ℝ) (Q : Matrix (Fin d) (Fin r) ℝ) (hQ : Qᵀ * Q = 1) :
    score (tag (crest e) w) (fun l => (ω l, X l)) (⟨Q, hQ⟩ : St d (Fin r)) = scored e w ω X Q := by
  unfold score scored
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  change crest e (toLp 2 (Qᵀ *ᵥ X l)) + ⟪w (ω l), toLp 2 (Qᵀ *ᵥ X l)⟫ = _
  unfold crest; ring

theorem probe_marks (h : Simplex r e) {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {β : ℝ} (hw : Seeds ν w N L β) {v z : ℕ → Ev r} (f : Feasible e p L v z) {b : ℝ → ℝ} (hb : Good b) :
    tale p v z ≤ √r * (energy (chi e) b + trace L * b 0 / 2) := by
  refine le_of_forall_pos_le_add fun ε' hε' => ?_
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, ε' = 4 * ε := ⟨ε' / 4, by positivity, by ring⟩
  have : Nonempty (Fin r) := ⟨⟨0, h.pos⟩⟩
  have : Nonempty Y := ν.nonempty_of_neZero
  have tg : Tags ν w β := ⟨hw.mw, hw.bw, by
    have i : Integrable w ν := (integrable_const β).mono' hw.mw.aestronglyMeasurable (Eventually.of_forall hw.bw)
    refine ext_inner_left ℝ fun a => ?_
    rw [← integral_inner i, hw.cen, inner_zero_right]⟩
  have lo := tag_loose (crest_lip h).mild tg
  have li := tag_lip (crest_lip h) tg
  have m0 := crest_center h (ν := ν) lo
  set V := ∫ q : Y × (Fin r → ℝ), tag (crest e) w q.1 q.2 ^ 2 ∂ν.prod (gauss (Fin r)) with hV
  obtain ⟨P, hP, lim⟩ := products_attain h hw f hε
  let d : ℕ → ℕ := fun k => k + 1
  let n : ℕ → ℕ := fun k => (k + 1) ^ 2
  have hd : Tendsto d atTop atTop := tendsto_add_atTop_nat 1
  have hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop := by
    refine ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).congr fun k => ?_
    simp only [n, d, Function.comp]
    push_cast
    have : (k:ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have up := tag_up h.pos (crest_lip h) one_pos (crest_mean h) tg (chi_curve h) (fun s hs => chi_ser h hs) hd hn hb hε
  rw [mark_trace hw] at up
  let A : ∀ k, Set ((Fin (n k) → Y) × (Fin (n k) → Fin (d k) → ℝ)) := fun k => {q | ε < |scored e w q.1 q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) - tale p v z|}
  have bad : Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => ν).prod (datalaw (n k) (d k))) (A k)) atTop (𝓝 0) := lim hd hn
  have bad' : ∀ᶠ k in atTop, (|tale p v z| + ε) * ((Measure.pi fun _ : Fin (n k) => ν).prod (datalaw (n k) (d k))).real (A k) < ε := by
    have a := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp bad).const_mul (|tale p v z| + ε)
    rw [ENNReal.toReal_zero, mul_zero] at a
    exact a.eventually_lt_const hε
  have sq' : ∀ᶠ k in atTop, V / d k < ε ^ 2 := (tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd)).eventually_lt_const (by positivity)
  obtain ⟨k, k1, k2, k3, k4⟩ := (up.and (bad'.and (sq'.and (hd.eventually_ge_atTop r)))).exists
  have d0 : 0 < d k := Nat.succ_pos k
  have n0 : 0 < n k := pow_pos (Nat.succ_pos k) 2
  have mA : MeasurableSet (A k) := measurableSet_lt measurable_const ((scored_meas hw.mw ((P (n k) (d k)).result_meas (2 * p) measurable_fst measurable_snd)).sub_const _).abs
  have low := lower_mean lo li m0 n0 d0 k4 (⟨base (d k) r, base_frame k4⟩ : St (d k) (Fin r)) (zip_law ν (n k) (d k)) mA (T := tale p v z) hε fun q hq => by
    have a := score_le_peak lo (fun l => (q.1 l, q.2 l)) (⟨(P (n k) (d k)).result (2 * p) q.1 q.2, hP _ _ k4 _ _⟩ : St (d k) (Fin r))
    rw [scored_score] at a
    have hq' : ¬ ε < |scored e w q.1 q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) - tale p v z| := hq
    have c := (abs_le.mp (not_lt.mp hq')).1
    linarith
  rw [← hV] at low
  have j4 : V / d k / ε ≤ ε := by rw [div_le_iff₀ hε]; linarith [sq ε]
  linarith

/-- **The price of extra predictions.** -/
theorem probe (h : Simplex r e) {L : Mt r} (hL : L.PosSemidef) {v z : ℕ → Ev r} (f : Feasible e p L v z) {b : ℝ → ℝ} (hb : Good b) : tale p v z ≤ √r * (energy (chi e) b + trace L * b 0 / 2) := by
  obtain ⟨w, β, hw⟩ := seeds_exist hL
  exact probe_marks h hw f hb
end GaussianCenters
#print axioms GaussianCenters.probe
