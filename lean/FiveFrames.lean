import FiveMarked
import FiveProbe
import FiveMinim
import FiveHead
/-! **Lemma 3 (Replacement)** and **Proposition 4 (Frame comparison)** as stated in the paper, for the centered Gaussian field
`Z` with covariance `ξ(QᵀV)` on frames, and for `Z^L(Q) = Z(Q) + ⟨G L^{1/2}, Q⟩` with an independent standard Gaussian matrix `G`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {W : ℝ} {n d : ℕ → ℕ}

/-- The covariance `ξ(QᵀV)` at two frames, for `f = max_j e_j · y`. -/
def xicov (e : Fin (r + 1) → Ev r) {d : ℕ} (u v : St d (Fin r)) : ℝ := xi (top e) ((fr u)ᵀ * fr v)

/-- `Z^L(Q) = Z(Q) + ⟨G L^{1/2}, Q⟩`. -/
def withlin {Ω : Type*} {d : ℕ} (Z : St d (Fin r) → Ω → ℝ) (G : Ω → Fin d → Fin r → ℝ) (L : Mt r) (u : St d (Fin r)) (ω : Ω) : ℝ :=
  Z u ω + ∑ i, ∑ j, (Matrix.of (G ω) * CFC.sqrt L) i j * fr u i j

theorem xi_shift {f : Ev r → ℝ} (h : ∀ R : Mt r, Integrable (fun z => f (left z)) (coupled R) ∧ Integrable (fun z => f (right z)) (coupled R)) (a : ℝ) (R : Mt r) : xi (fun x => f x - a) R = xi f R := by
  have : IsProbabilityMeasure (coupled R) := by unfold coupled; infer_instance
  exact (covariance_sub_const_left (h R).1 a).trans (covariance_sub_const_right (h R).2 a)

theorem left_int {f : Ev r → ℝ} {C : ℝ} (h : Mild C f) (R : Mt r) : Integrable (fun z => f (left z)) (coupled R) ∧ Integrable (fun z => f (right z)) (coupled R) := by
  have i : Integrable (fun z : EuclideanSpace ℝ (Fin r ⊕ Fin r) => C * (1 + ‖z‖)) (coupled R) := ((integrable_const (1:ℝ)).add (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin r ⊕ Fin r)) (fromBlocks 1 R Rᵀ 1))).norm).const_mul C
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h.le 0); simpa using this
  have l (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : ‖left z‖ ≤ ‖z‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have q (z : EuclideanSpace ℝ (Fin r ⊕ Fin r)) : ‖right z‖ ≤ ‖z‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨i.mono' (h.meas.comp left_meas).aestronglyMeasurable (Eventually.of_forall fun z => (h.le _).trans (mul_le_mul_of_nonneg_left (by linarith [l z]) C0)),
    i.mono' (h.meas.comp right_meas).aestronglyMeasurable (Eventually.of_forall fun z => (h.le _).trans (mul_le_mul_of_nonneg_left (by linarith [q z]) C0))⟩

theorem xi_crest (h : Simplex r e) (R : Mt r) : xi (crest e) R = xi (top e) R := xi_shift (left_int (top_lip h).mild) _ R

theorem marks_pos (t : Tags ν w W) : (marks ν w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp only [conjTranspose_apply, star_trivial, marks, mul_comm]) fun x => ?_
  have c (i : Fin r) : MemLp (fun y => w y i) 2 ν := by
    refine (memLp_const W).mono' ((measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp t.meas)).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    exact (PiLp.norm_apply_le (w y) i).trans (t.le y)
  rw [star_trivial]
  exact (integral_nonneg fun y => sq_nonneg _).trans_eq (mix_sq (μ := ν) (φ := fun i y => w y i) c x)

theorem root_square {L : Mt r} (hL : L.PosSemidef) : (CFC.sqrt L)ᵀ * CFC.sqrt L = L := by
  have S0 : (CFC.sqrt L).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)
  have s : (CFC.sqrt L)ᵀ = CFC.sqrt L := by simpa using S0.isHermitian.eq
  rw [s]; exact CFC.sqrt_mul_sqrt_self L (nonneg_iff_posSemidef.mpr hL)

/-- The law of the pair `(Z, G)` in the definition of `Z^L`. -/
structure MarkField {Ω : Type*} [MeasurableSpace Ω] (e : Fin (r + 1) → Ev r) {d : ℕ} (Z : St d (Fin r) → Ω → ℝ) (G : Ω → Fin d → Fin r → ℝ) (P : Measure Ω) : Prop where
  field : GaussField Z P (xicov e)
  normal : HasLaw G (Measure.pi fun _ : Fin d => gauss (Fin r)) P
  indep : IndepFun (fun ω u => Z u ω) G P

theorem MarkField.row {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {Z : St d (Fin r) → Ω → ℝ} {G : Ω → Fin d → Fin r → ℝ} {P : Measure Ω} (g : MarkField e Z G P) (h : Simplex r e) (t : Tags ν w W) (hd : r ≤ d) :
    GaussField (withlin Z G (marks ν w)) P (rowcov (tag (crest e) w) ν) := by
  have a := g.field.add_linear (CFC.sqrt (marks ν w)) g.normal g.indep
  have c : rowcov (tag (crest e) w) ν = fun u v : St d (Fin r) => xicov e u v + trace ((CFC.sqrt (marks ν w))ᵀ * CFC.sqrt (marks ν w) * ((fr u)ᵀ * fr v)) := by
    funext u v
    rw [root_square (marks_pos t), tag_cov (crest_lip h).mild (crest_mean h) t hd, xi_crest h]; rfl
  rw [c]; exact a

section limits
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)} {Z : ∀ k, St (d k) (Fin r) → Ω k → ℝ} {G : ∀ k, Ω k → Fin (d k) → Fin r → ℝ}

theorem shift_seq {a b : ℕ → ℝ} (K : ℕ) (h : Tendsto (fun k => a (k + K) - b (k + K)) atTop (𝓝 0)) : Tendsto (fun k => a k - b k) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat (f := fun k => a k - b k) K).mp h

/-- **Lemma 3 (Replacement)**, first part: `E sup_Q D^L(Q) = d^{-1/2} E sup_Q Z^L(Q) + o(1)`, where
`D^L(Q) = (nd)^{-1/2} ∑ (f(QᵀX_l) - a + w_l · QᵀX_l)` with bounded centered marks `w_l` of second moment `L = marks ν w`. -/
theorem replacement_marked (h : Simplex r e) (t : Tags ν w W) (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (g : ∀ k, MarkField e (Z k) (G k) (P k)) :
    Tendsto (fun k => ∫ z, (⨆ u, (√((n k : ℝ) * d k))⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ (z l).2)) - radius r + ⟪w (z l).1, toLp 2 ((fr u)ᵀ *ᵥ (z l).2)⟫)) ∂rowlaw ν (n k) (d k)
      - (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, withlin (Z k) (G k) (marks ν w) u ω ∂P k) atTop (𝓝 0) := by
  have : Nonempty Y := ν.nonempty_of_neZero
  rw [← radius_eq h]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hd.eventually_ge_atTop r)
  refine shift_seq K ?_
  have s := tendsto_add_atTop_nat K
  exact replace_limit (d := fun k => d (k + K)) (n := fun k => n (k + K)) h.pos (tag_loose (crest_lip h).mild t) (tag_lip (crest_lip h) t) (by have := t.pos; linarith) (tag_mean (crest_lip h).mild (crest_mean h)) (hd.comp s) (hn.comp s)
    fun k => (g (k + K)).row h t (hK _ (Nat.le_add_left _ _))

theorem plain_row (h : Simplex r e) {d : ℕ} (hd : r ≤ d) (u v : St d (Fin r)) : rowcov (plain (crestrow e)) (Measure.dirac ()) u v = xicov e u v := by
  have a := plain_cov (crest_lip h).mild (crest_mean h) hd u v
  rw [xi_crest h] at a
  have m : Measurable fun p : Unit × (Fin d → ℝ) => rowval (plain (crestrow e)) p u * rowval (plain (crestrow e)) p v := (row_meas (crest_loose h) u).mul (row_meas (crest_loose h) v)
  rw [rowcov, Measure.dirac_prod, integral_map measurable_prodMk_left.aemeasurable m.aestronglyMeasurable]
  exact a

/-- The largest unmarked score as in the paper. -/
theorem best_eq (h : Simplex r e) {n d : ℕ} (X : Fin n → Fin d → ℝ) : best (crestrow e) X = ⨆ u : St d (Fin r), (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ X l)) - radius r) := by
  rw [← radius_eq h]; rfl

/-- **Lemma 3 (Replacement)** without marks: the means agree up to `o(1)`. -/
theorem replacement_plain (h : Simplex r e) (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (g : ∀ k, GaussField (Z k) (P k) (xicov e)) :
    Tendsto (fun k => ∫ X, (⨆ u : St (d k) (Fin r), (√((n k : ℝ) * d k))⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ X l)) - radius r)) ∂datalaw (n k) (d k)
      - (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, Z k u ω ∂P k) atTop (𝓝 0) := by
  simp only [← best_eq h]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hd.eventually_ge_atTop r)
  refine shift_seq K ?_
  have s := tendsto_add_atTop_nat K
  have a := replace_limit (ν := Measure.dirac ()) (Z := fun k => Z (k + K)) (P := fun k => P (k + K)) (d := fun k => d (k + K)) (n := fun k => n (k + K)) h.pos (crest_loose h) (fun _ => crest_lip h) one_pos (fun _ => crest_mean h) (hd.comp s) (hn.comp s)
    fun k => by
      have c : rowcov (plain (crestrow e)) (Measure.dirac ()) = (xicov e : St (d (k + K)) (Fin r) → St (d (k + K)) (Fin r) → ℝ) := by
        funext u v; exact plain_row h (hK _ (Nat.le_add_left _ _)) u v
      rw [c]; exact g (k + K)
  refine a.congr fun k => ?_
  have ne := state_nonempty (hK (k + K) (Nat.le_add_left _ _))
  congr 1
  rw [← (unmark_law (n := n (k + K)) (d := d (k + K))).map_eq, integral_map unmark_law.measurable.aemeasurable (peak_meas (crest_loose h) fun _ => crest_lip h).aestronglyMeasurable]
  rfl

/-- **Lemma 3 (Replacement)**, second part: the unmarked supremum differs from its mean by `o_p(1)`. -/
theorem replacement_near (h : Simplex r e) (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => datalaw (n k) (d k) {X | ε ≤ |(⨆ u : St (d k) (Fin r), (√((n k : ℝ) * d k))⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ X l)) - radius r))
      - ∫ X, (⨆ u : St (d k) (Fin r), (√((n k : ℝ) * d k))⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ X l)) - radius r)) ∂datalaw (n k) (d k)|}) atTop (𝓝 0) := by
  simp only [← best_eq h]
  refine (ENNReal.tendsto_toReal_zero_iff (fun k => measure_ne_top _ _)).mp ?_
  have up : Tendsto (fun k => 2 * Real.exp (-(ε ^ 2 * d k / (5 * (1 ^ 2 + 1))))) atTop (𝓝 0) := by
    rw [← mul_zero (2:ℝ)]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul 2
    refine Tendsto.atTop_div_const (by norm_num) (Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hd))
  refine squeeze_zero' (Eventually.of_forall fun k => ENNReal.toReal_nonneg) ?_ up
  have big : ∀ᶠ k in atTop, 0 < n k := by
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    by_contra c
    rw [Nat.eq_zero_of_not_pos c] at hk; simp at hk
  filter_upwards [hd.eventually_ge_atTop r, big] with k hk hn0
  have ne := state_nonempty hk
  exact best_conc (crest_loose h) (crest_lip h) zero_le_one hn0 (h.pos.trans_le hk) hε.le

/-- **Proposition 4 (Frame comparison)**, first part: `d^{-1/2} E sup_Q Z(Q) → M_k = √r · P(χ)`. -/
theorem frame_benchmark (h : Simplex r e) (hd : Tendsto d atTop atTop) (g : ∀ k, GaussField (Z k) (P k) (xicov e)) :
    Tendsto (fun k => (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, Z k u ω ∂P k) atTop (𝓝 (√r * width (chi e))) := by
  have : Nonempty (Fin r) := ⟨⟨0, h.pos⟩⟩
  have hn : Tendsto (fun k => (((d k + 1) ^ 2 : ℕ) : ℝ) / d k) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hd)
    filter_upwards [hd.eventually_ge_atTop 1] with k hk
    have : (0:ℝ) < d k := by exact_mod_cast hk
    rw [Function.comp_apply, le_div_iff₀ this]; push_cast; nlinarith
  have a := replacement_plain h hd hn g
  simp only [← best_eq h] at a
  have tot : total (plain (crestrow e)) (Measure.dirac ()) = agree (crest e) := by
    funext R; simp only [total, integral_dirac]; rfl
  have b := peak_limit (ν := Measure.dirac ()) h.pos (crest_loose h) (fun _ => crest_lip h) one_pos (fun _ => crest_mean h) hd hn (W := crown e) (by rw [tot]; exact crown_cold h)
  have b' : Tendsto (fun k => ∫ X, best (crestrow e) X ∂datalaw ((d k + 1) ^ 2) (d k)) atTop (𝓝 (crown e)) := by
    refine b.congr' ?_
    filter_upwards [hd.eventually_ge_atTop r] with k hk
    have ne := state_nonempty hk
    rw [← (unmark_law (n := (d k + 1) ^ 2) (d := d k)).map_eq, integral_map unmark_law.measurable.aemeasurable (peak_meas (crest_loose h) fun _ => crest_lip h).aestronglyMeasurable]
    rfl
  have c := b'.sub a
  rw [sub_zero] at c
  exact c.congr fun k => by ring

/-- Every positive semidefinite matrix is the second moment matrix of a bounded centered mark. -/
theorem tags_exist {L : Mt r} (hL : L.PosSemidef) : ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (_ : IsProbabilityMeasure ν) (w : Y → Ev r) (W : ℝ), Tags ν w W ∧ marks ν w = L ∧ ∫ y, ‖w y‖ ^ 2 ∂ν = trace L := by
  obtain ⟨w, β, s⟩ := seeds_exist hL
  refine ⟨_, inferInstance, tosses.prod tosses, inferInstance, w, β, ⟨s.mw, s.bw, ?_⟩, ?_, mark_trace s⟩
  · have i : Integrable w (tosses.prod tosses) := (integrable_const β).mono' s.mw.aestronglyMeasurable (Eventually.of_forall s.bw)
    refine ext_inner_left ℝ fun a => ?_
    rw [← integral_inner i, s.cen, inner_zero_right]
  · ext i j
    have := s.cov (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [marks, EuclideanSpace.inner_single_left] using this

/-- **Proposition 4 (Frame comparison)**, second part: for every fixed `L ⪰ 0`,
`limsup d^{-1/2} E sup_Q Z^L(Q) ≤ M_k + (√r / 2) B(0) tr L` for the optimal profile `B` (written `P` in the paper). -/
theorem frame_marked (h : Simplex r e) {L : Mt r} (hL : L.PosSemidef) (hd : Tendsto d atTop atTop) (g : ∀ k, MarkField e (Z k) (G k) (P k)) {B : ℝ → ℝ} (hB : Good B) (opt : energy (chi e) B = width (chi e)) :
    limsup (fun k => (((√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, withlin (Z k) (G k) L u ω ∂P k : ℝ) : EReal)) atTop ≤ ((√r * width (chi e) + √r / 2 * B 0 * trace L : ℝ) : EReal) := by
  have : Nonempty (Fin r) := ⟨⟨0, h.pos⟩⟩
  obtain ⟨Y, _, ν, _, w, W, t, rfl, tr⟩ := tags_exist hL
  have hn : Tendsto (fun k => (((d k + 1) ^ 2 : ℕ) : ℝ) / d k) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hd)
    filter_upwards [hd.eventually_ge_atTop 1] with k hk
    have : (0:ℝ) < d k := by exact_mod_cast hk
    rw [Function.comp_apply, le_div_iff₀ this]; push_cast; nlinarith
  have a := replacement_marked h t hd hn g
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz => ?_
  have hz' : √r * width (chi e) + √r / 2 * B 0 * trace (marks ν w) < z := EReal.coe_lt_coe_iff.mp hz
  set δ := (z - (√r * width (chi e) + √r / 2 * B 0 * trace (marks ν w))) / 2 with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have up := tag_up h.pos (crest_lip h) one_pos (crest_mean h) t (chi_curve h) (fun s hs => chi_ser h hs) hd hn hB δ0
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [up, a.eventually (Ioo_mem_nhds (neg_lt_zero.mpr δ0) δ0)] with k h1 h2
  rw [EReal.coe_le_coe_iff]
  rw [← radius_eq h] at h2
  have h3 : -δ < ∫ z, peak (tag (crest e) w) z ∂rowlaw ν ((d k + 1) ^ 2) (d k) - (√(d k : ℝ))⁻¹ * ∫ ω, ⨆ u, withlin (Z k) (G k) (marks ν w) u ω ∂P k := h2.1
  rw [tr, opt] at h1
  linarith
end limits
end GaussianCenters
#print axioms GaussianCenters.replacement_marked
#print axioms GaussianCenters.replacement_plain
#print axioms GaussianCenters.replacement_near
#print axioms GaussianCenters.frame_benchmark
#print axioms GaussianCenters.frame_marked
#print axioms GaussianCenters.tags_exist
