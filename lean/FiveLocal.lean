import FiveGain
import FiveNearest
import FivePeak
import FiveConc
/-! **Localization** (Lemma 2): the score of every competitive tuple of sites is at most the score of its nearest optimum, up to a vanishing error. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The score `S(A)` of a tuple of sites. -/
def sitescore (e : Fin (r + 1) → Ev r) (X : Fin n → Fin d → ℝ) (A : Fin (r + 1) → Ev d) : ℝ :=
  (value X A - mean (top e) ^ 2 / 2) / (mean (top e) * √((d:ℝ) / n))

/-- The score `D(Q)` of a frame. -/
def framescore (e : Fin (r + 1) → Ev r) (X : Fin n → Fin d → ℝ) (u : St d (Fin r)) : ℝ :=
  (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ X l)) - mean (top e))

theorem worth_sites (h : Simplex r e) {a : ℝ} (ha : 0 ≤ a) (u : St d (Fin r)) (x : Fin d → ℝ) : worth (sites a e u) x = a * top e (toLp 2 ((fr u)ᵀ *ᵥ x)) - a ^ 2 / 2 := by
  have one (j) : ‖sites a e u j‖ ^ 2 = a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [sites, star_trivial, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have uu : (fr u)ᵀ * fr u = 1 := u.2
    rw [dotProduct_mulVec, vecMul_mulVec, uu, vecMul_one]
    have := h.one j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    rw [this]; ring
  have q (j) : x ⬝ᵥ (sites a e u j).ofLp - ‖sites a e u j‖ ^ 2 / 2 = a * ⟪e j, toLp 2 ((fr u)ᵀ *ᵥ x)⟫ - a ^ 2 / 2 := by
    rw [one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [sites, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_mulVec, mulVec_transpose]
  refine le_antisymm (worth_le fun j => ?_) ?_
  · rw [q]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left (le_top e _ j) ha) _
  · obtain ⟨j, hj⟩ := exists_top e (toLp 2 ((fr u)ᵀ *ᵥ x))
    rw [hj, ← q]; exact worth_ge _ x j

/-- **The simplex in a frame has exactly the score of the frame.** -/
theorem score_sites (h : Simplex r e) (n0 : 0 < n) (d0 : 0 < d) (X : Fin n → Fin d → ℝ) (u : St d (Fin r)) :
    sitescore e X (sites (mean (top e)) e u) = framescore e X u := by
  obtain ⟨a0, -, -⟩ := pop_best h
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  set a := mean (top e)
  have e1 : value X (sites a e u) - a ^ 2 / 2 = a * ((n:ℝ)⁻¹ * ∑ l, (top e (toLp 2 ((fr u)ᵀ *ᵥ X l)) - a)) := by
    simp only [value, worth_sites h a0.le]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have e2 : (n:ℝ)⁻¹ = √((d:ℝ) / n) * (√((n:ℝ) * d))⁻¹ := by
    rw [Real.sqrt_div' _ n1.le, Real.sqrt_mul n1.le]
    have s1 := Real.sqrt_pos.mpr n1
    have s2 := Real.sqrt_pos.mpr d1
    field_simp
    rw [Real.sq_sqrt n1.le]
  have s := Real.sqrt_pos.mpr (div_pos d1 n1)
  rw [sitescore, framescore]
  change (value X (sites a e u) - a ^ 2 / 2) / (a * _) = _
  rw [e1, e2]
  have a1 := a0.ne'
  have s1 := s.ne'
  rw [mul_assoc, mul_div_mul_left _ _ a1, mul_div_cancel_left₀ _ s1]

theorem pop_sites (h : Simplex r e) (hd : r ≤ d) (u : St d (Fin r)) : popvalue (sites (mean (top e)) e u) = mean (top e) ^ 2 / 2 := by
  obtain ⟨a0, -, -⟩ := pop_best h
  have m : Measurable fun x : Fin r → ℝ => top e (toLp 2 x) := (top_lip h).mild.meas.comp (PiLp.continuous_toLp 2 _).measurable
  have q : ∫ x : Fin d → ℝ, top e (toLp 2 ((fr u)ᵀ *ᵥ x)) ∂gauss (Fin d) = mean (top e) := by
    rw [frame_score hd u m, ← gau_gauss m]; rfl
  have i : Integrable (fun x : Fin d → ℝ => top e (toLp 2 ((fr u)ᵀ *ᵥ x))) (gauss (Fin d)) := by
    by_contra c
    rw [integral_undef c] at q
    exact a0.ne q
  simp only [popvalue, worth_sites h a0.le]
  rw [integral_sub (i.const_mul _) (integrable_const _), integral_const_mul, q]
  simp only [integral_const, probReal_univ, one_smul]; ring

/-- The field at a flat parameter is the normalized deviation from the population. -/
theorem fld_value {ρ : ℝ} (hρ : 0 ≤ ρ) (n0 : 0 < n) (d0 : 0 < d) (X : Fin n → Fin d → ℝ) {a : Pr d (r + 1)} (ha : ‖a‖ ≤ 1) :
    value X (fun j => ρ • col a j) - popvalue (fun j => ρ • col a j) = √((d:ℝ) / n) * fld (Measure.dirac ()) (near ρ) (fun l => ((), X l)) a := by
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have e1 : rowmean (Measure.dirac ()) (near ρ) a = popvalue fun j => ρ • col a j := by
    simp only [rowmean, near_worth hρ ha]
    rw [Measure.dirac_prod, integral_map (by fun_prop) ?_]; · rfl
    have := ((near_slide (d := d) (r := r) hρ (Measure.dirac ())).meas a).aestronglyMeasurable (μ := (gauss (Fin d)).map (Prod.mk ()))
    exact this.congr (Eventually.of_forall fun p => near_worth hρ ha p)
  have e2 : (n:ℝ)⁻¹ = √((d:ℝ) / n) * (√((n:ℝ) * d))⁻¹ := by
    rw [Real.sqrt_div' _ n1.le, Real.sqrt_mul n1.le]
    have s1 := Real.sqrt_pos.mpr n1
    have s2 := Real.sqrt_pos.mpr d1
    field_simp
    rw [Real.sq_sqrt n1.le]
  rw [fld, e1, ← mul_assoc, ← e2, Finset.sum_sub_distrib, value]
  simp only [near_worth hρ ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- A modulus bounds the field on the unit ball. -/
theorem fld_ball {ρ : ℝ} {z : Fin n → Unit × (Fin d → ℝ)} {ε g : ℝ} (hε : 0 < ε)
    (h : ∀ a b : Pr d (r + 1), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → dist a b ≤ ε → |fld (Measure.dirac ()) (near ρ) z a - fld (Measure.dirac ()) (near ρ) z b| ≤ g) {a : Pr d (r + 1)} (ha : ‖a‖ ≤ 1) :
    |fld (Measure.dirac ()) (near ρ) z a| ≤ (⌈ε⁻¹⌉₊ + 1 : ℕ) * g := by
  set N := ⌈ε⁻¹⌉₊ + 1 with hN
  have N0 : (0:ℝ) < N := by rw [hN]; positivity
  have Ne : (N:ℝ)⁻¹ ≤ ε := by
    rw [inv_le_comm₀ N0 hε, hN]; push_cast; linarith [Nat.le_ceil ε⁻¹]
  have z0 : fld (Measure.dirac ()) (near ρ) z (0 : Pr d (r + 1)) = 0 := by
    have q (p : Unit × (Fin d → ℝ)) : near ρ (0 : Pr d (r + 1)) p = 0 := by
      have q (j : Fin (r + 1)) : ρ * cross (0 : Pr d (r + 1)) p.2 j - ρ ^ 2 * cutsq ‖col (0 : Pr d (r + 1)) j‖ / 2 = 0 := by
        have e : col (0 : Pr d (r + 1)) j = 0 := by ext i; rfl
        rw [col_cross, e]; simp [cutsq]
      simp only [near, q, Finset.sup'_const]
    simp [fld, rowmean, q]
  have step (i : ℕ) (hi : i ≤ N) : |fld (Measure.dirac ()) (near ρ) z (((i:ℝ) / N) • a)| ≤ i * g := by
    induction i with
    | zero => simp [z0]
    | succ i ih =>
      have k (j : ℕ) (hj : j ≤ N) : ‖((j:ℝ) / N) • a‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_one₀ ((div_le_one N0).mpr (by exact_mod_cast hj)) (norm_nonneg _) ha
      have s := h _ _ (k (i + 1) hi) (k i (by omega)) (by
        rw [dist_eq_norm, ← sub_smul, norm_smul]
        have : ((i + 1 : ℕ):ℝ) / N - (i:ℝ) / N = (N:ℝ)⁻¹ := by push_cast; field_simp; ring
        rw [this, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr N0)]
        exact (mul_le_of_le_one_right (inv_nonneg.mpr N0.le) ha).trans Ne)
      have t := abs_sub_abs_le_abs_sub (fld (Measure.dirac ()) (near ρ) z ((((i + 1 : ℕ):ℝ) / N) • a)) (fld (Measure.dirac ()) (near ρ) z (((i:ℝ) / N) • a))
      have := ih (by omega)
      push_cast at s t ⊢; linarith
  have := step N le_rfl
  rwa [div_self N0.ne', one_smul] at this

theorem above_mono {R S : ℝ} (h : R ≤ S) (x : ℝ) : above S x ^ 2 ≤ above R x ^ 2 :=
  pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith) le_rfl) 2

theorem pack_sq (A : Fin (r + 1) → Ev d) : ‖pack A‖ ^ 2 = ∑ j, ‖A j‖ ^ 2 := norm_cols (pack A)

/-- The frame `u` gives an optimum nearest to the tuple `A`. -/
def Nearest (e : Fin (r + 1) → Ev r) (A : Fin (r + 1) → Ev d) (u : St d (Fin r)) : Prop :=
  ∀ v : St d (Fin r), ∑ j, ‖A j - sites (mean (top e)) e u j‖ ^ 2 ≤ ∑ j, ‖A j - sites (mean (top e)) e v j‖ ^ 2

/-- One data set: the deterministic part of the localization. -/
theorem local_core (h : Simplex r e) (n0 : 0 < n) (d0 : 0 < d) (hd : r ≤ d) {X : Fin n → Fin d → ℝ} {R ρ ε εf g η₁ η₂ δ B τ : ℝ} (R0 : 0 ≤ R) (Ra : mean (top e) ^ 2 + 1 < R ^ 2) (ρ0 : 0 < ρ)
    (hρ : (r + 1) * R ^ 2 = ρ ^ 2) (hη₁ : 0 < η₁) (hε : 0 < ε) (hf : εf = (ρ * ε) ^ 2)
    (far : ∀ v : Ev d, ‖v‖ = 1 → ∑ l, above R (X l ⬝ᵥ v.ofLp) ^ 2 ≤ η₁ / (r + 1) * n)
    (st₁ : ∀ A : Fin (r + 1) → Ev d, mean (top e) ^ 2 / 2 - η₁ ≤ popvalue A → ∀ i j, |⟪A i, A j⟫ - mean (top e) ^ 2 * ⟪e i, e j⟫| ≤ 1)
    (st₂ : ∀ A : Fin (r + 1) → Ev d, mean (top e) ^ 2 / 2 - η₂ ≤ popvalue A → ∀ i j, |⟪A i, A j⟫ - mean (top e) ^ 2 * ⟪e i, e j⟫| ≤ δ)
    (nf : ∀ A : Fin (r + 1) → Ev d, (∀ i j, |⟪A i, A j⟫ - mean (top e) ^ 2 * ⟪e i, e j⟫| ≤ δ) → ∃ u : St d (Fin r), ∑ j, ‖A j - sites (mean (top e)) e u j‖ ^ 2 ≤ εf)
    (md : ∀ a b : Pr d (r + 1), ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → dist a b ≤ ε → |fld (Measure.dirac ()) (near ρ) (fun l => ((), X l)) a - fld (Measure.dirac ()) (near ρ) (fun l => ((), X l)) b| ≤ g)
    (hg : g < mean (top e) * τ)
    (s₁ : √((d:ℝ) / n) * (mean (top e) * B + (⌈ε⁻¹⌉₊ + 1 : ℕ) * (mean (top e) * τ)) ≤ η₁ / 2)
    (s₂ : √((d:ℝ) / n) * (mean (top e) * B + (⌈ε⁻¹⌉₊ + 1 : ℕ) * (mean (top e) * τ)) ≤ η₂)
    {A : Fin (r + 1) → Ev d} {q : St d (Fin r)} (hq : Nearest e A q) (hA : -B ≤ sitescore e X A) : sitescore e X A ≤ framescore e X q + τ := by
  obtain ⟨a0, -, -⟩ := pop_best h
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  set a := mean (top e) with ha
  set w := √((d:ℝ) / n) with hw
  have w0 : 0 < w := Real.sqrt_pos.mpr (div_pos d1 n1)
  set N : ℝ := ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  -- tuples in the ball follow the population
  have ball (A : Fin (r + 1) → Ev d) (hA : ∑ j, ‖A j‖ ^ 2 ≤ ρ ^ 2) : ‖ρ⁻¹ • pack A‖ ≤ 1 ∧ value X A - popvalue A = w * fld (Measure.dirac ()) (near ρ) (fun l => ((), X l)) (ρ⁻¹ • pack A) := by
    have k : ‖ρ⁻¹ • pack A‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ρ0), inv_mul_le_iff₀ ρ0, mul_one]
      exact abs_le_of_sq_le_sq' (by rw [pack_sq]; exact hA) ρ0.le |>.2
    refine ⟨k, ?_⟩
    have c : (fun j => ρ • col (ρ⁻¹ • pack A) j) = A := by
      funext j; ext i
      change ρ * (ρ⁻¹ * A j i) = A j i
      rw [← mul_assoc, mul_inv_cancel₀ ρ0.ne', one_mul]
    have := fld_value ρ0.le n0 d0 X k
    rwa [c] at this
  have dev (A : Fin (r + 1) → Ev d) (hA : ∑ j, ‖A j‖ ^ 2 ≤ ρ ^ 2) : value X A ≤ popvalue A + w * (N * (a * τ)) := by
    obtain ⟨k, k2⟩ := ball A hA
    have b := (le_abs_self _).trans ((fld_ball hε md k).trans (mul_le_mul_of_nonneg_left hg.le N0))
    have := mul_le_mul_of_nonneg_left b w0.le
    linarith
  have base : a ^ 2 / 2 - w * (a * B) ≤ value X A := by
    have : -B * (a * w) ≤ value X A - a ^ 2 / 2 := by
      have k : 0 < a * w := mul_pos a0 w0
      exact (le_div_iff₀ k).mp hA
    linarith
  -- far sites
  have pl := value_pull R0 (by positivity) far A
  have pb : ∑ j, ‖pull R (A j)‖ ^ 2 ≤ ρ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (pull_norm R0 (A j)) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hρ]; push_cast; ring
  have e1 : ((r:ℝ) + 1) * (η₁ / (r + 1)) / 2 = η₁ / 2 := by
    have : (r:ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [e1] at pl
  have c₁ := st₁ (fun j => pull R (A j)) (by have := dev _ pb; linarith)
  have small (j) : ‖pull R (A j)‖ < R := by
    have := (abs_le.mp (c₁ j j)).2
    rw [h.one, mul_one, real_inner_self_eq_norm_sq] at this
    exact lt_of_pow_lt_pow_left₀ 2 R0 (by linarith)
  have same (j) : ‖A j‖ ≤ R := by
    by_contra c
    have p : R < ‖A j‖ := not_le.mp c
    have := small j
    rw [pull, if_neg c, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ (R0.trans_lt p).ne'] at this
    exact lt_irrefl _ this
  have Ab : ∑ j, ‖A j‖ ^ 2 ≤ ρ ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (same j) 2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hρ]; push_cast; ring
  -- the nearest optimum
  obtain ⟨u, hu⟩ := nf A (st₂ A (by have := dev _ Ab; linarith))
  have cl := (hq u).trans hu
  set U := sites a e q with hU
  have Ub : ∑ j, ‖U j‖ ^ 2 ≤ ρ ^ 2 := by
    have one (j) : ‖U j‖ ^ 2 = a ^ 2 := by
      have := worth_sites h a0.le q 0
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [hU, sites, star_trivial, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have uu : (fr q)ᵀ * fr q = 1 := q.2
      rw [dotProduct_mulVec, vecMul_mulVec, uu, vecMul_one]
      have := h.one j
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
      rw [this]; ring
    simp only [one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hρ]; push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  obtain ⟨k1, k2⟩ := ball A Ab
  obtain ⟨m1, m2⟩ := ball U Ub
  have close : dist (ρ⁻¹ • pack A) (ρ⁻¹ • pack U) ≤ ε := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ρ0), inv_mul_le_iff₀ ρ0]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← hf]
    refine le_trans (le_of_eq ?_) cl
    exact pack_sq fun j => A j - U j
  have f := (le_abs_self _).trans (md _ _ k1 m1 close)
  have p1 := pop_le h A
  have p2 : popvalue U = a ^ 2 / 2 := pop_sites h hd q
  have s : sitescore e X U = framescore e X q := score_sites h n0 d0 X q
  rw [← s, sitescore, sitescore, ← ha, ← hw]
  have k : 0 < a * w := mul_pos a0 w0
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ k]
  have := mul_le_mul_of_nonneg_left (f.trans hg.le) w0.le
  rw [mul_sub, ← k2, ← m2] at this
  linarith

/-- **Lemma 2 (localization).** For every fixed `B`, uniformly over all tuples of sites with score at least `-B`
and all nearest optima, the score is at most the score of the nearest optimum up to a vanishing error. A measurable choice of the nearest optimum exists by `exists_nearest`. -/
theorem localize (h : Simplex r e) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop)
    (B : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun k => (datalaw (n k) (d k)).real {X | ∃ A u, Nearest e A u ∧ -B ≤ sitescore e X A ∧ framescore e X u + τ < sitescore e X A}) atTop (𝓝 0) := by
  obtain ⟨a0, -, -⟩ := pop_best h
  set a := mean (top e) with ha
  have r1 : (0:ℝ) < r + 1 := by positivity
  obtain ⟨η₁, hη₁, st₁⟩ := pop_stable h (δ := 1) one_pos
  obtain ⟨R₀, R0, far⟩ := far_rows (show 0 < η₁ / (r + 1) by positivity)
  set R := R₀ + a + 1 with hR
  set ρ := √(r + 1) * R with hρ
  have Rp : 0 < R := by positivity
  have ρ0 : 0 < ρ := by positivity
  rw [Metric.tendsto_atTop']
  intro θ hθ
  obtain ⟨ε, hε, md⟩ := Slide.modulus (ν := Measure.dirac ()) (K := ρ + ρ ^ 2) (m := r + 1) (by positivity) (by omega) (show 0 < a * τ * (θ / 3) by positivity)
  obtain ⟨δ, hδ, nf⟩ := near_frame h a0 (show 0 < (ρ * ε) ^ 2 by positivity)
  obtain ⟨η₂, hη₂, st₂⟩ := pop_stable h hδ
  have w0 : Tendsto (fun k => √((d k : ℝ) / n k)) atTop (𝓝 0) := by
    have := (hn.inv_tendsto_atTop).sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun k => ?_
    simp [inv_div]
  have w1 := w0.mul_const (a * B + (⌈ε⁻¹⌉₊ + 1 : ℕ) * (a * τ))
  rw [zero_mul] at w1
  have fz := far n d hd hn
  have evn : ∀ᶠ k in atTop, 0 < n k := by
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    by_contra c
    rw [Nat.eq_zero_of_not_pos c] at hk
    simp at hk
  have all := (w1.eventually (gt_mem_nhds (show 0 < η₁ / 2 by positivity))).and ((w1.eventually (gt_mem_nhds hη₂)).and ((fz.eventually (gt_mem_nhds (show 0 < θ / 3 by positivity))).and (evn.and ((hd.eventually_gt_atTop 0).and (hd.eventually_ge_atTop r)))))
  obtain ⟨M, hM⟩ := eventually_atTop.mp all
  refine ⟨M, fun k hk => ?_⟩
  obtain ⟨s₁, s₂, fk, n0, d0, rd⟩ := hM k hk.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  obtain ⟨g, g1, g2, g3, g4⟩ := md (d k) (n k) d0 n0 (near ρ) (near_slide ρ0.le _)
  -- transport to unmarked data
  have mu := unmark_law (n := n k) (d := d k)
  have g4' : ∀ᵐ X ∂datalaw (n k) (d k), ∀ b c : Pr (d k) (r + 1), ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → dist b c ≤ ε → |fld (Measure.dirac ()) (near ρ) (unmark X) b - fld (Measure.dirac ()) (near ρ) (unmark X) c| ≤ g (unmark X) := mu.quasiMeasurePreserving.ae g4
  have i' : Integrable (fun X => g (unmark X)) (datalaw (n k) (d k)) := mu.integrable_comp_of_integrable g1
  have m' : ∫ X, g (unmark X) ∂datalaw (n k) (d k) ≤ a * τ * (θ / 3) := by
    refine le_trans (le_of_eq ?_) g3
    rw [← mu.map_eq, integral_map mu.measurable.aemeasurable]
    rw [mu.map_eq]; exact g1.aestronglyMeasurable
  have mark : (datalaw (n k) (d k)).real {X | a * τ ≤ g (unmark X)} ≤ θ / 3 := by
    have := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun X => g2 (unmark X)) i' (a * τ)
    have p : 0 < a * τ := by positivity
    exact le_of_mul_le_mul_left (this.trans m') p
  set T := {X : Fin (n k) → Fin (d k) → ℝ | ∀ b c : Pr (d k) (r + 1), ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → dist b c ≤ ε → |fld (Measure.dirac ()) (near ρ) (unmark X) b - fld (Measure.dirac ()) (near ρ) (unmark X) c| ≤ g (unmark X)} with hT
  have T0 : (datalaw (n k) (d k)).real Tᶜ = 0 := by
    rw [measureReal_def, show datalaw (n k) (d k) Tᶜ = 0 from g4', ENNReal.toReal_zero]
  refine (measureReal_mono (s₂ := ({X | ∃ v : Ev (d k), ‖v‖ = 1 ∧ η₁ / (r + 1) * n k < ∑ l, above R₀ (X l ⬝ᵥ v.ofLp) ^ 2} ∪ {X | a * τ ≤ g (unmark X)}) ∪ Tᶜ) ?_).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_le_add (measureReal_union_le _ _) T0.le).trans_lt (by linarith)))
  rintro X ⟨A, u, hu, hA, big⟩
  by_contra out
  simp only [mem_union, mem_compl_iff, not_or, not_not] at out
  obtain ⟨⟨o1, o2⟩, o3⟩ := out
  have o1' : ∀ v : Ev (d k), ‖v‖ = 1 → ∑ l, above R (X l ⬝ᵥ v.ofLp) ^ 2 ≤ η₁ / (r + 1) * n k := fun v hv => by
    refine (Finset.sum_le_sum fun l _ => above_mono (show R₀ ≤ R by rw [hR]; linarith) _).trans ?_
    by_contra c
    exact o1 ⟨v, hv, not_le.mp c⟩
  have o2' : g (unmark X) < a * τ := not_le.mp o2
  refine absurd (local_core h n0 d0 rd Rp.le ?_ ρ0 ?_ hη₁ hε rfl o1' (st₁ _) (st₂ _) (nf _ rd) o3 o2' s₁.le s₂.le hu hA) (not_le.mpr big)
  · rw [← ha, hR]; nlinarith
  · rw [hρ, mul_pow, Real.sq_sqrt r1.le]
end GaussianCenters
#print axioms GaussianCenters.localize
