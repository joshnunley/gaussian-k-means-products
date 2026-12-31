import FiveList
import FiveCrown
/-! **Averages over the rows, uniformly over the frame.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm Frame0)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

theorem crowd_tail {φ : Ev r → ℝ} {L : ℝ} (lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (L0 : 0 ≤ L) (mφ : Measurable φ) (hφ : ∀ x, φ x ∈ Icc (0:ℝ) 1) (N : ℕ) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (small : 2 * L * θ ≤ ε) :
    (noise (Fin n) (Fin d)).real {ξ | Tight N ξ ∧ ∃ v, gram v (Finset.range N) = 1 ∧ n * (∫ x, φ x ∂gau (1 : Mt r) + 2 * ε) < ∑ l, φ (tally v (Finset.range N) ξ l)} ≤
      (1 + 2 * √r / θ) ^ (N * r) * Real.exp (-(ε ^ 2 / 2 * n)) := by
  classical
  obtain ⟨S, S1, S2, S3⟩ := exists_net (E := EuclideanSpace ℝ (Fin N × Fin r)) (R := √r) (Real.sqrt_nonneg _) hθ (S := {x | gram (spread x) (Finset.range N) = 1}) fun x hx => by
    have a := squash_norm (N := N) hx
    have b : squash N (spread x) = x := by ext p; simp [squash, spread]
    rw [b] at a
    exact Real.le_sqrt_of_sq_le a.le
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at S3
  set m := ∫ x, φ x ∂gau (1 : Mt r) with hm
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have i : Integrable φ (gau (1 : Mt r)) := Integrable.of_bound mφ.aestronglyMeasurable 1 (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hφ x).1]; exact (hφ x).2)
  have m0 : 0 ≤ m := integral_nonneg fun x => (hφ x).1
  have m1 : m ≤ 1 := by
    have := integral_mono i (integrable_const (1:ℝ)) fun x => (hφ x).2
    rwa [integral_const, probReal_univ, one_smul] at this
  let bad (x : EuclideanSpace ℝ (Fin N × Fin r)) : Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := {ξ | n * ε ≤ ∑ l, (φ (tally (spread x) (Finset.range N) ξ l) - m)}
  have tail {x} (hx : x ∈ S) : (noise (Fin n) (Fin d)).real (bad x) ≤ Real.exp (-(ε ^ 2 / 2 * n)) := by
    have law := tally_law (n := n) (d := d) (spread x) (Finset.range N)
    rw [show gram (spread x) (Finset.range N) = 1 from S1 x hx] at law
    have mS : MeasurableSet {w : Fin n → Ev r | n * ε ≤ ∑ l, (φ (w l) - m)} := measurableSet_le measurable_const (Finset.measurable_sum _ fun l _ => (mφ.comp (measurable_pi_apply l)).sub_const _)
    have e : bad x = tally (spread x) (Finset.range N) ⁻¹' {w | n * ε ≤ ∑ l, (φ (w l) - m)} := rfl
    rw [e, measureReal_def, law.measure_preimage mS.nullMeasurableSet]
    rcases Nat.eq_zero_or_pos n with z | n1
    · subst z; simp
    have n1' : (0:ℝ) < n := Nat.cast_pos.mpr n1
    refine (hoeff (gau (1 : Mt r)) (F := fun _ x => φ x - m) (fun _ => mφ.sub_const _) (a := fun _ => 1) (B := n) (fun l g => ?_) (fun l => ?_) (by simp) (by positivity)).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    · rw [abs_le]; constructor <;> linarith [(hφ g).1, (hφ g).2]
    · rw [integral_sub i (integrable_const _)]; simp [hm]
    · rw [le_div_iff₀ (by positivity)]; exact le_of_eq (by ring)
  have sub : {ξ | Tight N ξ ∧ ∃ v, gram v (Finset.range N) = 1 ∧ n * (m + 2 * ε) < ∑ l, φ (tally v (Finset.range N) ξ l)} ⊆ ⋃ x ∈ S, bad x := by
    rintro ξ ⟨ht, v, hv, big⟩
    obtain ⟨x, hx, dx⟩ := S2 (squash N v) (by
      change gram (spread (squash N v)) (Finset.range N) = 1
      rw [gram_congr fun k hk => spread_squash v (Finset.mem_range.mp hk), hv])
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    have dv : ∑ k ∈ Finset.range N, ‖v k - spread x k‖ ^ 2 ≤ θ ^ 2 := by
      have := spread_dist (squash N v) x
      rw [Finset.sum_congr rfl fun k hk => by rw [← spread_squash v (Finset.mem_range.mp hk)], this, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg dx 2
    have t := (tight_rows ht fun k => v k - spread x k).trans (mul_le_mul_of_nonneg_left dv (by positivity))
    have q (l) : tally (fun k => v k - spread x k) (Finset.range N) ξ l = tally v (Finset.range N) ξ l - tally (spread x) (Finset.range N) ξ l := by
      unfold tally; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [smul_sub]
    simp only [q] at t
    have s2 : √2 ≤ (2:ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have c : ∑ l, ‖tally v (Finset.range N) ξ l - tally (spread x) (Finset.range N) ξ l‖ ≤ n * (2 * θ) := by
      have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1:ℝ)) fun l => ‖tally v (Finset.range N) ξ l - tally (spread x) (Finset.range N) ξ l‖
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
      refine this.trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt t).trans_eq (by rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hθ.le])) (Real.sqrt_nonneg _)).trans ?_)
      have := Real.mul_self_sqrt n0
      calc √(n:ℝ) * (√2 * √n * θ) = (√n * √n) * (√2 * θ) := by ring
        _ ≤ n * (2 * θ) := by rw [this]; gcongr
    have k : ∑ l, φ (tally v (Finset.range N) ξ l) ≤ ∑ l, φ (tally (spread x) (Finset.range N) ξ l) + L * (n * (2 * θ)) := by
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left c L0) _)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun l _ => by linarith [(abs_le.mp (lip (tally v (Finset.range N) ξ l) (tally (spread x) (Finset.range N) ξ l))).2]
    change n * ε ≤ _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left small n0
    nlinarith
  refine (measureReal_mono sub (h₂ := measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun x hx => tail hx).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right S3 (Real.exp_pos _).le

/-- The matrix of a list of rows. -/
def stack (N : ℕ) (v : ℕ → Ev r) : Matrix (Fin N) (Fin r) ℝ := fun k i => v k i

theorem framed_gram {N : ℕ} (v : ℕ → Ev r) : (stack N v)ᵀ * stack N v = gram v (Finset.range N) := by
  ext i j
  unfold gram
  rw [mul_apply, Matrix.sum_apply, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun k hk => by rw [dif_pos (Finset.mem_range.mp hk)]; rfl

/-- A list of rows as a frame. -/
def framed {N : ℕ} (v : ℕ → Ev r) (h : gram v (Finset.range N) = 1) : St N (Fin r) := St.mk (stack N v) ((framed_gram v).trans h)

theorem framed_row {N : ℕ} {v : ℕ → Ev r} (h : gram v (Finset.range N) = 1) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (l : Fin n) :
    (toLp 2 ((fr (framed v h))ᵀ *ᵥ cols N ξ l) : Ev r) = tally v (Finset.range N) ξ l := by
  change toLp 2 ((stack N v)ᵀ *ᵥ cols N ξ l) = _
  ext i
  have a : (tally v (Finset.range N) ξ l) i = ∑ k ∈ Finset.range N, (ξ k).2 l * v k i := by
    unfold tally; rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
  rw [a, Finset.sum_range]
  change ∑ k : Fin N, v k i * (ξ k).2 l = _
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The negative of the centered row value. -/
def valley (e : Fin (r + 1) → Ev r) (x : Fin r → ℝ) : ℝ := -crestrow e x

theorem valley_loose (h : Simplex r e) : Loose (|crest e 0| + |(1:ℝ)|) (plain (valley e)) where
  meas := (crest_loose h).meas.neg
  le y x := by
    have := (crest_loose h).le y x
    change |-crestrow e x| ≤ _
    rw [abs_neg]; exact this

theorem valley_limit (h : Simplex r e) {n N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / N k) atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => datalaw (n k) (N k) {X | t ≤ |best (valley e) X - crown e|}) atTop (𝓝 0) := by
  have : Nonempty (Fin r) := ⟨⟨0, h.pos⟩⟩
  refine best_limit h.pos (valley_loose h) (L := 1) (fun x y => ?_) one_pos ?_ hN hn ?_ ht
  · have := crest_lip h y x
    rw [norm_sub_rev] at this
    change -crest e x ≤ -crest e y + _; linarith
  · change ∫ x, -crest e x ∂gau (1 : Mt r) = 0
    rw [integral_neg]
    have := crest_mean h
    unfold mean at this
    rw [this, neg_zero]
  · refine (crown_cold h).congr fun β => ?_
    have a : agree (fun x : Ev r => valley e x.ofLp) = agree (crest e) := by
      funext R
      unfold agree
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have : ∫ g', valley e (g + g').ofLp ∂gau (1 - R) = -∫ g', crest e (g + g') ∂gau (1 - R) := integral_neg _
      simp only [this, neg_sq]
    rw [a]

theorem valley_score (e : Fin (r + 1) → Ev r) {N : ℕ} (X : Fin n → Fin N → ℝ) (u : St N (Fin r)) : score (plain (valley e)) (unmark X) u = -framescore e X u := by
  unfold score framescore
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  rfl

/-- **The score of the fresh columns** is bounded, uniformly over the frame. -/
theorem drift_limit (h : Simplex r e) {n N : ℕ → ℕ} (d : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / N k) atTop atTop) :
    Tendsto (fun k => (noise (Fin (n k)) (Fin (d k))).real {ξ | ∃ v, gram v (Finset.range (N k)) = 1 ∧ crown e + 1 < |(√((n k : ℝ) * N k))⁻¹ * ∑ l, (top e (tally v (Finset.range (N k)) ξ l) - mean (top e))|}) atTop (𝓝 0) := by
  have l1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (frame_limit h hN hn one_pos)
  have l2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (valley_limit h hN hn one_pos)
  have l3 := l1.add l2
  rw [ENNReal.toReal_zero, add_zero] at l3
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun k => ?_) l3
  have p := cols_law (n := n k) (d := d k) (N k)
  set E₁ : Set (Fin (n k) → Fin (N k) → ℝ) := {X | 1 ≤ |best (crestrow e) X - crown e|}
  set E₂ : Set (Fin (n k) → Fin (N k) → ℝ) := {X | 1 ≤ |best (valley e) X - crown e|}
  have sub : {ξ : ℕ → (Fin (d k) → ℝ) × (Fin (n k) → ℝ) | ∃ v, gram v (Finset.range (N k)) = 1 ∧ crown e + 1 < |(√((n k : ℝ) * N k))⁻¹ * ∑ l, (top e (tally v (Finset.range (N k)) ξ l) - mean (top e))|} ⊆ cols (N k) ⁻¹' (E₁ ∪ E₂) := by
    rintro ξ ⟨v, hv, big⟩
    have s : (√((n k : ℝ) * N k))⁻¹ * ∑ l, (top e (tally v (Finset.range (N k)) ξ l) - mean (top e)) = framescore e (cols (N k) ξ) (framed v hv) := by
      unfold framescore; simp only [framed_row]
    rw [s] at big
    rcases lt_abs.mp big with b | b
    · refine Or.inl ?_
      have := frame_best h (cols (N k) ξ) (framed v hv)
      change 1 ≤ |best (crestrow e) (cols (N k) ξ) - crown e|
      exact le_trans (by linarith) (le_abs_self (best (crestrow e) (cols (N k) ξ) - crown e))
    · refine Or.inr ?_
      have := score_le_peak (valley_loose h) (unmark (cols (N k) ξ)) (framed v hv)
      rw [valley_score] at this
      change -framescore e (cols (N k) ξ) (framed v hv) ≤ best (valley e) (cols (N k) ξ) at this
      change 1 ≤ |best (valley e) (cols (N k) ξ) - crown e|
      exact le_trans (by linarith) (le_abs_self (best (valley e) (cols (N k) ξ) - crown e))
  refine (measureReal_mono sub (h₂ := measure_ne_top _ _)).trans ?_
  have t : (noise (Fin (n k)) (Fin (d k))) (cols (N k) ⁻¹' (E₁ ∪ E₂)) ≤ datalaw (n k) (N k) (E₁ ∪ E₂) := by
    rw [← p.map_eq]; exact Measure.le_map_apply p.measurable.aemeasurable _
  exact (ENNReal.toReal_mono (measure_ne_top _ _) t).trans (measureReal_union_le _ _)

/-- Quadratic forms of a matrix between zero and one change slowly. -/
theorem form_near {G : Mt r} (hG : G.PosSemidef) (h1 : ∀ x : Ev r, ‖x‖ = 1 → x.ofLp ⬝ᵥ G *ᵥ x.ofLp ≤ 1) {ζ : ℝ} (hζ : 0 < ζ) {w w' : Ev r} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1) (near : ‖w - w'‖ ≤ ζ) :
    w.ofLp ⬝ᵥ G *ᵥ w.ofLp ≤ w'.ofLp ⬝ᵥ G *ᵥ w'.ofLp + 2 * ζ := by
  have all (x : Ev r) : x.ofLp ⬝ᵥ G *ᵥ x.ofLp ≤ ‖x‖ ^ 2 := by
    by_cases c : x = 0
    · simp [c]
    have p : 0 < ‖x‖ := norm_pos_iff.mpr c
    have k := h1 (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc] at k
    rw [← mul_inv, inv_mul_le_iff₀ (by positivity)] at k
    linarith
  have sym (x y : Ev r) : x.ofLp ⬝ᵥ G *ᵥ y.ofLp = y.ofLp ⬝ᵥ G *ᵥ x.ofLp := by
    have := hG.1
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    congr 2
  set a := w - w' with ha
  set b := w + w' with hb
  have b2 : ‖b‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hw, hw']; norm_num)
  have q := hG.dotProduct_mulVec_nonneg (a - (ζ / 2) • b).ofLp
  simp only [star_trivial, ofLp_sub, ofLp_smul, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at q
  rw [sym b a] at q
  have d : a.ofLp ⬝ᵥ G *ᵥ b.ofLp = w.ofLp ⬝ᵥ G *ᵥ w.ofLp - w'.ofLp ⬝ᵥ G *ᵥ w'.ofLp := by
    simp only [ha, hb, ofLp_sub, ofLp_add, mulVec_add, sub_dotProduct, dotProduct_add]
    rw [sym w w']; ring
  rw [d] at q
  have A : a.ofLp ⬝ᵥ G *ᵥ a.ofLp ≤ ζ ^ 2 := (all a).trans (pow_le_pow_left₀ (norm_nonneg _) near 2)
  have B : b.ofLp ⬝ᵥ G *ᵥ b.ofLp ≤ 2 ^ 2 := (all b).trans (pow_le_pow_left₀ (norm_nonneg _) b2 2)
  have : ζ * (w.ofLp ⬝ᵥ G *ᵥ w.ofLp - w'.ofLp ⬝ᵥ G *ᵥ w'.ofLp) ≤ ζ * (2 * ζ) := by nlinarith [mul_le_mul_of_nonneg_left B (show 0 ≤ ζ / 2 * (ζ / 2) by positivity)]
  linarith [le_of_mul_le_mul_left this hζ]

theorem forecast_le_one (h : Simplex r e) (R : Mt r) {x : Ev r} (hx : ‖x‖ = 1) : x.ofLp ⬝ᵥ forecast e R *ᵥ x.ofLp ≤ 1 := by
  rw [forecast_quad h, agree_guess]
  have l (y) : |ballot e x y| ≤ 1 := (ballot_le h x y).trans_eq hx
  have := integral_mono_of_nonneg (μ := gau R) (f := fun y => guess (ballot e x) R y ^ 2) (g := fun _ => (1:ℝ)) (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _) (Eventually.of_forall fun y => by
    change _ ^ 2 ≤ (1:ℝ); rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (guess_le l R y))
  rwa [integral_const, probReal_univ, one_smul] at this

/-- The Lipschitz approximation predicts almost as well. -/
theorem soft_agree_abs (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) (hb : ∫ x, blur h τ x ∂gau (1 : Mt r) ≤ ε ^ 2) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) {w : Ev r} (hw : ‖w‖ = 1) :
    |agree (fun x => ⟪w, soft h τ x⟫) R - w.ofLp ⬝ᵥ forecast e R *ᵥ w.ofLp| ≤ 3 * ε := by
  rw [forecast_quad h]
  have cs : Continuous (soft h τ) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨(r + 1) * (2 / τ), by positivity⟩) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]; exact soft_lip h hτ x y
  have ms : Mild 1 fun x => ⟪w, soft h τ x⟫ := ⟨by fun_prop, fun x => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hw, one_mul, one_mul]; linarith [soft_norm h hτ x, norm_nonneg x]⟩
  have mb : Mild 1 (ballot e w) := ⟨ballot_meas w, fun x => by linarith [(ballot_le h w x).trans_eq hw, norm_nonneg x]⟩
  have a := agree_close ms mb h0 h1 (inv_pos.mpr hε)
  have bi : Integrable (blur h τ) (gau (1 : Mt r)) := Integrable.of_bound (blur_cont h hτ).aestronglyMeasurable 1 (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (blur_mem h hτ x).1]; exact (blur_mem h hτ x).2)
  have i1 : ∫ x, (⟪w, soft h τ x⟫ - ballot e w x) ^ 2 ∂gau (1 : Mt r) ≤ ε ^ 2 := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) bi (Eventually.of_forall fun x => ?_)).trans hb
    have m := blur_mem h hτ x
    have k := abs_real_inner_le_norm w (win e x - soft h τ x)
    rw [hw, one_mul, soft_near h hτ, inner_sub_right] at k
    change (⟪w, soft h τ x⟫ - ⟪w, win e x⟫) ^ 2 ≤ blur h τ x
    rw [← sq_abs, abs_sub_comm]
    nlinarith [abs_nonneg (⟪w, win e x⟫ - ⟪w, soft h τ x⟫), m.1, m.2]
  have i2 : ∫ x, (⟪w, soft h τ x⟫ + ballot e w x) ^ 2 ∂gau (1 : Mt r) ≤ 4 := by
    have := integral_mono_of_nonneg (μ := gau (1 : Mt r)) (f := fun x => (⟪w, soft h τ x⟫ + ballot e w x) ^ 2) (g := fun _ => (4:ℝ)) (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _) (Eventually.of_forall fun x => by
      have a := (abs_real_inner_le_norm w (soft h τ x)).trans (mul_le_mul_of_nonneg_left (soft_norm h hτ x) (norm_nonneg w))
      have b := ballot_le h w x
      rw [hw] at a b
      rw [mul_one] at a
      rw [abs_le] at a b
      change _ ^ 2 ≤ (4:ℝ)
      nlinarith [a.1, a.2, b.1, b.2])
    rwa [integral_const, probReal_univ, one_smul] at this
  have j1 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ ε⁻¹ / 2 by positivity)
  have j2 := mul_le_mul_of_nonneg_left i2 (show 0 ≤ (ε⁻¹)⁻¹ / 2 by positivity)
  have e1 : ε⁻¹ / 2 * ε ^ 2 = ε / 2 := by field_simp
  rw [inv_inv] at j2 a
  rw [e1] at j1
  linarith

theorem soft_agree (h : Simplex r e) {τ : ℝ} (hτ : 0 < τ) {ε : ℝ} (hε : 0 < ε) (hb : ∫ x, blur h τ x ∂gau (1 : Mt r) ≤ ε ^ 2) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) {w : Ev r} (hw : ‖w‖ = 1) :
    agree (fun x => ⟪w, soft h τ x⟫) R ≤ w.ofLp ⬝ᵥ forecast e R *ᵥ w.ofLp + 3 * ε := by
  linarith [(abs_le.mp (soft_agree_abs h hτ hε hb h0 h1 hw)).2]
end GaussianCenters
