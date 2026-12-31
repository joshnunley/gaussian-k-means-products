import FiveIdeal
/-! **The ideal row of a feasible list.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type*} [MeasurableSpace Y]

/-- A vector whose square is below a matrix is in its range, with a small preimage. -/
theorem exists_row {K : Mt r} (hK : K.PosSemidef) {z : Ev r} (h : vecMulVec z.ofLp z.ofLp ≤ K) : ∃ c : Ev r, K *ᵥ c.ofLp = z.ofLp ∧ c.ofLp ⬝ᵥ z.ofLp ≤ 1 := by
  have q (x : Ev r) : ⟪z, x⟫ ^ 2 ≤ x.ofLp ⬝ᵥ K *ᵥ x.ofLp := by
    have := (le_iff.mp h).dotProduct_mulVec_nonneg x.ofLp
    simp only [star_trivial, sub_mulVec, dotProduct_sub, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, sub_nonneg] at this
    have e1 : ⟪z, x⟫ = z.ofLp ⬝ᵥ x.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [e1, sq]
    rwa [dotProduct_comm x.ofLp z.ofLp] at this
  let T := toEuclideanLin K
  have sym : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hK.1
  have mem : z ∈ LinearMap.range T := by
    have o : (LinearMap.range T)ᗮ = LinearMap.ker T := sym.orthogonal_range
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range T), o, Submodule.mem_orthogonal]
    intro x hx
    have a : K *ᵥ x.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hx)
    have b := q x
    rw [a, dotProduct_zero] at b
    rw [real_inner_comm]
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm b (sq_nonneg _))
  obtain ⟨c, hc⟩ := mem
  have hc' : K *ᵥ c.ofLp = z.ofLp := congrArg WithLp.ofLp hc
  refine ⟨c, hc', ?_⟩
  have b := q c
  have e1 : ⟪z, c⟫ = c.ofLp ⬝ᵥ z.ofLp := by simp [PiLp.inner_apply, dotProduct]
  rw [hc', e1] at b
  by_contra k
  nlinarith

/-- The bilinear form of `C(R)`. -/
theorem forecast_form (h : Simplex r e) (R : Mt r) (a b : Ev r) : ∫ x, ⟪a, look e R x⟫ * ⟪b, look e R x⟫ ∂gau R = a.ofLp ⬝ᵥ forecast e R *ᵥ b.ofLp := by
  have c (i : Fin r) : Measurable fun x => look e R x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp look_meas
  have i (i j : Fin r) : Integrable (fun x => look e R x i * look e R x j) (gau R) := by
    refine Integrable.of_bound ((c i).mul (c j)).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    have q (a : Fin r) : ‖look e R x a‖ ≤ 1 := (PiLp.norm_apply_le _ a).trans (look_norm h R x)
    rw [norm_mul]; exact mul_le_one₀ (q i) (norm_nonneg _) (q j)
  have s (x : Ev r) : ⟪a, look e R x⟫ * ⟪b, look e R x⟫ = ∑ i, ∑ j, a i * b j * (look e R x i * look e R x j) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp; ring
  simp_rw [s]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (i k l).const_mul _, dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (i k l).const_mul _, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, forecast]; ring

theorem gram_bi (z : ℕ → Ev r) (K : Finset ℕ) (a b : Ev r) : a.ofLp ⬝ᵥ gram z K *ᵥ b.ofLp = ∑ k ∈ K, ⟪a, z k⟫ * ⟪b, z k⟫ := by
  unfold gram
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 (x : Ev r) : ⟪x, z k⟫ = (z k).ofLp ⬝ᵥ x.ofLp := by simp [PiLp.inner_apply, dotProduct]
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, e1, e1, dotProduct_comm a.ofLp]; ring

section
variable {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {B : ℝ}

/-- Against functions of the first coordinates, uniformly over the marks. -/
theorem foresee_mark (h : Simplex r e) {v : ℕ → Ev r} (hv : gram v (Finset.range p) = 1) {j : ℕ} (hj : j ≤ p) {f : Y × (Fin p → ℝ) → ℝ} (hf : Nice f) (dep : ∀ y, ∀ x x' : Fin p → ℝ, (∀ i : Fin p, i.1 < j → x i = x' i) → f (y, x) = f (y, x')) (a : Ev r) :
    ∫ q, f q * ⟪a, win e (head v p (pick q.2))⟫ ∂ν.prod (gauss (Fin p)) = ∫ q, f q * ⟪a, look e (gram v (Finset.range j)) (head v j (pick q.2))⟫ ∂ν.prod (gauss (Fin p)) := by
  have n1 : Nice fun q : Y × (Fin p → ℝ) => f q * ⟪a, win e (head v p (pick q.2))⟫ := hf.mul ⟨measurable_const.inner (win_meas.comp ((head_meas v p).comp measurable_snd)), ‖a‖, fun x => ballot_le h a _⟩
  have n2 : Nice fun q : Y × (Fin p → ℝ) => f q * ⟪a, look e (gram v (Finset.range j)) (head v j (pick q.2))⟫ := hf.mul ⟨measurable_const.inner (look_meas.comp ((head_meas v j).comp measurable_snd)), ‖a‖, fun x =>
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (look_norm h _ _))⟩
  rw [integral_prod _ (n1.int _), integral_prod _ (n2.int _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact foresee h hv hj (f := fun x => f (y, x)) (hf.comp (measurable_const.prodMk measurable_id)) (dep y) a

/-- A sign is orthogonal to all functions which do not see it. -/
theorem sign_null (hw : Seeds ν w N L B) (j : ℕ) {f : Y × (Fin p → ℝ) → ℝ} (hf : Nice f)
    (dep : ∀ y y' x, w y = w y' → (∀ i < j, N y i = N y' i) → f (y, x) = f (y', x)) : ∫ q, N q.1 j * f q ∂ν.prod (gauss (Fin p)) = 0 := by
  obtain ⟨τ, m, h1, h2, h3⟩ := hw.flip j
  have mp : MeasurePreserving (Prod.map τ id) (ν.prod (gauss (Fin p))) (ν.prod (gauss (Fin p))) := m.prod (MeasurePreserving.id _)
  have mm : Measurable fun q : Y × (Fin p → ℝ) => N q.1 j * f q := ((hw.mN j).comp measurable_fst).mul hf.1
  have a : ∫ q, N q.1 j * f q ∂ν.prod (gauss (Fin p)) = ∫ q, -(N q.1 j * f q) ∂ν.prod (gauss (Fin p)) := by
    conv_lhs => rw [← mp.map_eq, integral_map mp.measurable.aemeasurable mm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change N (τ q.1) j * f (τ q.1, q.2) = -(N q.1 j * f (q.1, q.2))
    rw [h3, dep (τ q.1) q.1 q.2 (h1 _) fun i hi => h2 _ _ hi.ne]; ring
  rw [integral_neg] at a
  linarith

/-- **The ideal row.** -/
theorem ideal (h : Simplex r e) (hw : Seeds ν w N L B) {v z : ℕ → Ev r} (f : Feasible e p L v z) : ∃ (c : ℕ → Ev r) (s : ℕ → ℝ),
    (∀ i < p, ∀ j < p, ∫ q, die (fun j => look e (gram v (Finset.range j))) v z c s w N i q.1 (pick q.2) * die (fun j => look e (gram v (Finset.range j))) v z c s w N j q.1 (pick q.2) ∂ν.prod (gauss (Fin p)) = if i = j then 1 else 0) ∧
    ∀ i < p, ∀ a : Ev r, ∫ q, die (fun j => look e (gram v (Finset.range j))) v z c s w N i q.1 (pick q.2) * (⟪a, win e (head v p (pick q.2))⟫ + ⟪a, w q.1⟫) ∂ν.prod (gauss (Fin p)) = ⟪a, z i⟫ := by
  set K : ℕ → Mt r := fun j => forecast e (gram v (Finset.range j)) + L - gram z (Finset.range j) with hK
  have row (j) : ∃ c : Ev r, j < p → K j *ᵥ c.ofLp = (z j).ofLp ∧ c.ofLp ⬝ᵥ (z j).ofLp ≤ 1 := by
    by_cases hj : j < p
    · have a := f.predict j hj
      have g1 : gram z (Finset.range (j + 1)) = gram z (Finset.range j) + vecMulVec (z j).ofLp (z j).ofLp := by unfold gram; rw [Finset.sum_range_succ]
      have b : vecMulVec (z j).ofLp (z j).ofLp ≤ K j := by
        rw [g1] at a
        exact le_sub_iff_add_le'.mpr a
      have k : (K j).PosSemidef := by
        have v0 : (0 : Mt r) ≤ vecMulVec (z j).ofLp (z j).ofLp := by
          have := gram_pos z {j}
          unfold gram at this
          rw [Finset.sum_singleton] at this
          exact this.nonneg
        exact nonneg_iff_posSemidef.mp (v0.trans b)
      obtain ⟨c, hc⟩ := exists_row k b
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun k => absurd k hj⟩
  choose c hc using row
  refine ⟨c, fun j => √(1 - (c j).ofLp ⬝ᵥ (z j).ofLp), ?_⟩
  set s : ℕ → ℝ := fun j => √(1 - (c j).ofLp ⬝ᵥ (z j).ofLp) with hs
  set ψ : ℕ → Ev r → Ev r := fun j => look e (gram v (Finset.range j)) with hψ
  set μ := ν.prod (gauss (Fin p)) with hμ
  set D : ℕ → Y × (Fin p → ℝ) → ℝ := fun i q => die ψ v z c s w N i q.1 (pick q.2) with hD
  have mψ (j) : Measurable (ψ j) := look_meas
  have bψ (j x) : ‖ψ j x‖ ≤ 1 := look_norm h _ x
  have nD (j) : Nice (D j) := (die_nice v z c s hw mψ bψ j).1
  have nw (a : Ev r) : Nice fun q : Y × (Fin p → ℝ) => ⟪a, w q.1⟫ := ⟨measurable_const.inner (hw.mw.comp measurable_fst), ‖a‖ * B, fun q =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw.bw _) (norm_nonneg _))⟩
  have nl (j) (a : Ev r) : Nice fun q : Y × (Fin p → ℝ) => ⟪a, ψ j (head v j (pick q.2))⟫ := ⟨measurable_const.inner ((mψ j).comp ((head_meas v j).comp measurable_snd)), ‖a‖, fun q =>
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (bψ j _))⟩
  have nW (a : Ev r) : Nice fun q : Y × (Fin p → ℝ) => ⟪a, win e (head v p (pick q.2))⟫ := ⟨measurable_const.inner (win_meas.comp ((head_meas v p).comp measurable_snd)), ‖a‖, fun x => ballot_le h a _⟩
  have dx (i j) (hij : i ≤ j) (y) (x x' : Fin p → ℝ) (hx : ∀ i : Fin p, i.1 < j → x i = x' i) : D i (y, x) = D i (y, x') := by
    refine die_congr ψ v z c s w N rfl (fun k hk => ?_) fun _ _ => rfl
    unfold pick
    split_ifs with l
    · exact hx ⟨k, l⟩ (hk.trans_le hij)
    · rfl
  -- the claim for all steps before `j`
  have main (j) (hj : j ≤ p) : (∀ i < j, ∀ i' < j, ∫ q, D i q * D i' q ∂μ = if i = i' then 1 else 0) ∧ ∀ i < j, ∀ a : Ev r, ∫ q, D i q * (⟪a, win e (head v p (pick q.2))⟫ + ⟪a, w q.1⟫) ∂μ = ⟪a, z i⟫ := by
    induction j with
    | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ j ih =>
      have jp : j < p := hj
      obtain ⟨ih1, ih2⟩ := ih jp.le
      obtain ⟨c1, c2⟩ := hc j jp
      set P : Ev r → Y × (Fin p → ℝ) → ℝ := fun a q => ⟪a, ψ j (head v j (pick q.2))⟫ + ⟪a, w q.1⟫ with hP
      set U : Ev r → Y × (Fin p → ℝ) → ℝ := fun a q => ∑ i ∈ Finset.range j, D i q * ⟪a, z i⟫ with hU
      have nP (a) : Nice (P a) := (nl j a).add (nw a)
      have nU (a) : Nice (U a) := Nice.sum _ fun i _ => (nD i).mul (Nice.const _)
      have see (i) (hi : i ≤ j) (a : Ev r) : ∫ q, D i q * (⟪a, win e (head v p (pick q.2))⟫ + ⟪a, w q.1⟫) ∂μ = ∫ q, D i q * P a q ∂μ := by
        simp only [hP, mul_add]
        rw [integral_add (((nD i).mul (nW a)).int μ) (((nD i).mul (nw a)).int μ), integral_add (((nD i).mul (nl j a)).int μ) (((nD i).mul (nw a)).int μ)]
        congr 1
        exact foresee_mark h f.frame jp.le (nD i) (fun y x x' hx => dx i j hi y x x' hx) a
      have A1 (i) (hi : i < j) (a : Ev r) : ∫ q, D i q * P a q ∂μ = ⟪a, z i⟫ := by rw [← see i hi.le, ih2 i hi]
      have A2 (g : Y × (Fin p → ℝ) → ℝ) (ng : Nice g) (a : Ev r) : ∫ q, g q * U a q ∂μ = ∑ i ∈ Finset.range j, (∫ q, D i q * g q ∂μ) * ⟪a, z i⟫ := by
        simp only [hU, Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ => (ng.mul ((nD i).mul (Nice.const _))).int μ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun q => by ring)
      have A3 (i) (hi : i < j) (a : Ev r) : ∫ q, D i q * U a q ∂μ = ⟪a, z i⟫ := by
        rw [A2 _ (nD i), Finset.sum_eq_single i]
        · rw [ih1 i hi i hi, if_pos rfl, one_mul]
        · intro m hm hmi; rw [ih1 m (Finset.mem_range.mp hm) i hi, if_neg hmi, zero_mul]
        · exact fun k => absurd (Finset.mem_range.mpr hi) k
      have A4 (a b : Ev r) : ∫ q, P a q * P b q ∂μ = a.ofLp ⬝ᵥ (forecast e (gram v (Finset.range j)) + L) *ᵥ b.ofLp := by
        have t1 : ∫ q : Y × (Fin p → ℝ), ⟪a, ψ j (head v j (pick q.2))⟫ * ⟪b, ψ j (head v j (pick q.2))⟫ ∂μ = a.ofLp ⬝ᵥ forecast e (gram v (Finset.range j)) *ᵥ b.ofLp := by
          rw [integral_prod _ (((nl j a).mul (nl j b)).int _)]
          simp only [integral_const, probReal_univ, one_smul]
          have im := integral_map (μ := gauss (Fin p)) (pick_meas v (Finset.range j)).aemeasurable (f := fun x => ⟪a, look e (gram v (Finset.range j)) x⟫ * ⟪b, look e (gram v (Finset.range j)) x⟫) ((measurable_const.inner look_meas).mul (measurable_const.inner look_meas)).aestronglyMeasurable
          rw [pick_law v (p := p) (Finset.range_subset_range.mpr jp.le)] at im
          rw [← forecast_form h, im]
          rfl
        have t2 : ∫ q : Y × (Fin p → ℝ), ⟪a, w q.1⟫ * ⟪b, w q.1⟫ ∂μ = a.ofLp ⬝ᵥ L *ᵥ b.ofLp := by
          rw [integral_prod _ (((nw a).mul (nw b)).int _)]
          simp only [integral_const, probReal_univ, one_smul]
          exact hw.cov a b
        have t3 (a b : Ev r) : ∫ q : Y × (Fin p → ℝ), ⟪a, w q.1⟫ * ⟪b, ψ j (head v j (pick q.2))⟫ ∂μ = 0 := by
          have := integral_prod_mul (μ := ν) (ν := gauss (Fin p)) (fun y => ⟪a, w y⟫) fun x => ⟪b, ψ j (head v j (pick x))⟫
          rw [this, hw.cen, zero_mul]
        have ex (q) : P a q * P b q = ⟪a, ψ j (head v j (pick q.2))⟫ * ⟪b, ψ j (head v j (pick q.2))⟫ + ⟪a, w q.1⟫ * ⟪b, w q.1⟫ + (⟪a, w q.1⟫ * ⟪b, ψ j (head v j (pick q.2))⟫ + ⟪b, w q.1⟫ * ⟪a, ψ j (head v j (pick q.2))⟫) := by simp only [hP]; ring
        simp only [ex]
        rw [integral_add ((((nl j a).mul (nl j b)).add ((nw a).mul (nw b))).int μ) ((((nw a).mul (nl j b)).add ((nw b).mul (nl j a))).int μ), integral_add (((nl j a).mul (nl j b)).int μ) (((nw a).mul (nw b)).int μ),
          integral_add (((nw a).mul (nl j b)).int μ) (((nw b).mul (nl j a)).int μ), t1, t2, t3, t3, add_mulVec, dotProduct_add]
        ring
      have A5 (a b : Ev r) : ∫ q, P a q * U b q ∂μ = a.ofLp ⬝ᵥ gram z (Finset.range j) *ᵥ b.ofLp := by
        rw [A2 _ (nP a), gram_bi]
        exact Finset.sum_congr rfl fun i hi => by rw [A1 i (Finset.mem_range.mp hi)]
      have A6 (a b : Ev r) : ∫ q, U a q * U b q ∂μ = a.ofLp ⬝ᵥ gram z (Finset.range j) *ᵥ b.ofLp := by
        rw [A2 _ (nU a), gram_bi]
        exact Finset.sum_congr rfl fun i hi => by rw [A3 i (Finset.mem_range.mp hi)]
      set W : Y × (Fin p → ℝ) → ℝ := fun q => P (c j) q - U (c j) q with hWd
      have nWj : Nice W := (nP _).sub (nU _)
      have Dj (q) : D j q = W q + s j * N q.1 j := by
        have a : U (c j) q = ⟪c j, told ψ v z c s w N j q.1 (pick q.2)⟫ := by
          rw [told_sum, inner_sum]; exact Finset.sum_congr rfl fun i _ => (inner_smul_right _ _ _).symm
        change ⟪c j, ψ j (head v j (pick q.2)) + w q.1 - told ψ v z c s w N j q.1 (pick q.2)⟫ + s j * N q.1 j = _
        rw [inner_sub_right, inner_add_right, ← a]
      have nN : Nice fun q : Y × (Fin p → ℝ) => N q.1 j := ⟨(hw.mN j).comp measurable_fst, 1, fun q => by
        have := hw.sN q.1 j
        rw [← sq_abs] at this
        nlinarith [abs_nonneg (N q.1 j)]⟩
      have dD (i) (hi : i < j) (y y' x) (h1 : w y = w y') (h2 : ∀ i < j, N y i = N y' i) : D i (y, x) = D i (y', x) :=
        die_congr ψ v z c s w N h1 (fun _ _ => rfl) fun k hk => h2 k (by omega)
      have dP (a) (y y') (x : Fin p → ℝ) (h1 : w y = w y') : P a (y, x) = P a (y', x) := by simp only [hP, h1]
      have dU (a) (y y') (x : Fin p → ℝ) (h1 : w y = w y') (h2 : ∀ i < j, N y i = N y' i) : U a (y, x) = U a (y', x) :=
        Finset.sum_congr rfl fun i hi => by rw [dD i (Finset.mem_range.mp hi) y y' x h1 h2]
      have dW (y y') (x : Fin p → ℝ) (h1 : w y = w y') (h2 : ∀ i < j, N y i = N y' i) : W (y, x) = W (y', x) := by
        simp only [hWd]; rw [dP _ y y' x h1, dU _ y y' x h1 h2]
      -- pairings with a function `g` which does not see the new sign
      have pair (g : Y × (Fin p → ℝ) → ℝ) (ng : Nice g) (dg : ∀ y y' x, w y = w y' → (∀ i < j, N y i = N y' i) → g (y, x) = g (y', x)) : ∫ q, g q * D j q ∂μ = ∫ q, g q * P (c j) q ∂μ - ∫ q, g q * U (c j) q ∂μ := by
        have ex (q) : g q * D j q = (g q * P (c j) q - g q * U (c j) q) + s j * (N q.1 j * g q) := by rw [Dj]; simp only [hWd]; ring
        simp only [ex]
        rw [integral_add (((ng.mul (nP _)).sub (ng.mul (nU _))).int μ) (((Nice.const _).mul (nN.mul ng)).int μ), integral_const_mul, sign_null hw j ng dg, mul_zero, add_zero, integral_sub ((ng.mul (nP _)).int μ) ((ng.mul (nU _)).int μ)]
      have B1 (i) (hi : i < j) : ∫ q, D i q * D j q ∂μ = 0 := by
        rw [pair _ (nD i) (dD i hi), A1 i hi, A3 i hi, sub_self]
      have cz : 0 ≤ 1 - (c j).ofLp ⬝ᵥ (z j).ofLp := by linarith
      have quad : (c j).ofLp ⬝ᵥ (forecast e (gram v (Finset.range j)) + L) *ᵥ (c j).ofLp - (c j).ofLp ⬝ᵥ gram z (Finset.range j) *ᵥ (c j).ofLp = (c j).ofLp ⬝ᵥ (z j).ofLp := by
        rw [← c1, hK]; simp only [sub_mulVec, dotProduct_sub]
      have B2 : ∫ q, D j q * D j q ∂μ = 1 := by
        have ex (q) : D j q * D j q = W q * D j q + (s j * (N q.1 j * W q) + s j ^ 2) := by
          have := hw.sN q.1 j
          rw [Dj]; linear_combination (s j) ^ 2 * this
        simp only [ex]
        rw [integral_add ((nWj.mul (nD j)).int μ) ((((Nice.const _).mul (nN.mul nWj)).add (Nice.const _)).int μ), integral_add (((Nice.const _).mul (nN.mul nWj)).int μ) (integrable_const _), integral_const_mul, sign_null hw j nWj dW, mul_zero, zero_add,
          integral_const, probReal_univ, one_smul, pair W nWj dW, hs]
        simp only [Real.sq_sqrt cz]
        have e1 : ∫ q, W q * P (c j) q ∂μ = (c j).ofLp ⬝ᵥ (z j).ofLp := by
          have ex (q) : W q * P (c j) q = P (c j) q * P (c j) q - P (c j) q * U (c j) q := by simp only [hWd]; ring
          simp only [ex]
          rw [integral_sub (((nP _).mul (nP _)).int μ) (((nP _).mul (nU _)).int μ), A4, A5, quad]
        have e2 : ∫ q, W q * U (c j) q ∂μ = 0 := by
          have ex (q) : W q * U (c j) q = P (c j) q * U (c j) q - U (c j) q * U (c j) q := by simp only [hWd]; ring
          simp only [ex]
          rw [integral_sub (((nP _).mul (nU _)).int μ) (((nU _).mul (nU _)).int μ), A5, A6, sub_self]
        rw [e1, e2]; ring
      have B3 (a : Ev r) : ∫ q, D j q * (⟪a, win e (head v p (pick q.2))⟫ + ⟪a, w q.1⟫) ∂μ = ⟪a, z j⟫ := by
        rw [see j le_rfl]
        have ex : ∫ q, D j q * P a q ∂μ = ∫ q, P a q * D j q ∂μ := integral_congr_ae (Eventually.of_forall fun q => mul_comm _ _)
        rw [ex, pair (P a) (nP a) fun y y' x h1 _ => dP a y y' x h1, A4, A5]
        have : ⟪a, z j⟫ = a.ofLp ⬝ᵥ (z j).ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
        rw [this, ← c1, hK]; simp only [sub_mulVec, dotProduct_sub]
      refine ⟨fun i hi i' hi' => ?_, fun i hi a => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with a | a <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with b | b
        · exact ih1 i a i' b
        · subst b; rw [if_neg a.ne]; exact B1 i a
        · subst a; rw [if_neg b.ne']
          have := B1 i' b
          rw [← this]; exact integral_congr_ae (Eventually.of_forall fun q => mul_comm _ _)
        · subst a; subst b; rw [if_pos rfl]; exact B2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with b | b
        · exact ih2 i b a
        · subst b; exact B3 a
  exact main p le_rfl
end
end GaussianCenters
#print axioms GaussianCenters.ideal
