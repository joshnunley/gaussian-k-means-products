import FiveOracle
import FiveConc
import FiveLink
/-! **Predictable weights.** A weighted sum over the rows, with weights fixed before some of the Gaussian columns, is at most the
size of the conditional prediction of the summand. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm glue measurable_glue glue_lt glue_ge measure_glue_le)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ}

/-- Hoeffding's inequality for independent rows. -/
theorem hoeff {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {F : Fin n → E → ℝ} (mF : ∀ l, Measurable (F l)) {a : Fin n → ℝ}
    (hF : ∀ l x, |F l x| ≤ a l) (h0 : ∀ l, ∫ x, F l x ∂μ = 0) {B t : ℝ} (hs : ∑ l, a l ^ 2 ≤ B) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin n => μ).real {w | t ≤ ∑ l, F l (w l)} ≤ Real.exp (-(t ^ 2 / (2 * B))) := by
  rcases isEmpty_or_nonempty E with em | ⟨⟨x0⟩⟩
  · exact absurd (measure_univ (μ := μ)) (by rw [univ_eq_empty_iff.mpr em]; simp)
  have a0 (l) : 0 ≤ a l := (abs_nonneg _).trans (hF l x0)
  let c : Fin n → ℝ≥0 := fun l => (‖a l - -a l‖₊ / 2) ^ 2
  have hc (l) : (c l : ℝ) = a l ^ 2 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith [a0 l])]; ring
  have sub (l) : HasSubgaussianMGF (F l) (c l) μ := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (mF l).aemeasurable (Eventually.of_forall fun x => abs_le.mp (hF l x)) (h0 l)
  have ind : iIndepFun (fun l (z : Fin n → E) => F l (z l)) (Measure.pi fun _ : Fin n => μ) := iIndepFun_pi (X := F) fun l => (mF l).aemeasurable
  have sub' (l) : HasSubgaussianMGF (fun z : Fin n → E => F l (z l)) (c l) (Measure.pi fun _ : Fin n => μ) := by
    have hp := measurePreserving_eval (fun _ : Fin n => μ) l
    have := sub l
    rw [← hp.map_eq] at this
    exact HasSubgaussianMGF.of_map hp.measurable.aemeasurable this
  have S : ∑ l, (c l : ℝ) ≤ B := by rw [Finset.sum_congr rfl fun l _ => hc l]; exact hs
  have S0 : 0 ≤ ∑ l, (c l : ℝ) := Finset.sum_nonneg fun l _ => (c l).2
  rcases ht.eq_or_lt with t0 | t0
  · rw [← t0]; norm_num
  rcases S0.eq_or_lt with z | z
  · have al (l) : a l = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => (c l).2).mp z.symm l (Finset.mem_univ l)
      change (c l : ℝ) = 0 at this
      rw [hc] at this; exact pow_eq_zero_iff two_ne_zero |>.mp this
    have : {w : Fin n → E | t ≤ ∑ l, F l (w l)} = ∅ := by
      ext w
      have : ∑ l, F l (w l) = 0 := Finset.sum_eq_zero fun l _ => abs_nonpos_iff.mp ((hF l _).trans_eq (al l))
      simp [this, t0]
    rw [this, measureReal_empty]; positivity
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun ind (c := c) (s := Finset.univ) (fun l _ => sub' l) ht).trans (Real.exp_le_exp.mpr ?_)
  have S' : ((∑ l, c l : ℝ≥0) : ℝ) = ∑ l, (c l : ℝ) := NNReal.coe_sum _ _
  rw [neg_div, neg_le_neg_iff, S']
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

/-- The first columns of the noise as a data matrix. -/
def cols (N : ℕ) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) : Fin n → Fin N → ℝ := fun l k => (ξ k).2 l

theorem flip_law (N n : ℕ) : MeasurePreserving (fun (Y : Fin N → Fin n → ℝ) l k => Y k l) (datalaw N n) (datalaw n N) := by
  have q (a b : ℕ) : Measurable fun (X : Fin a → Fin b → ℝ) (p : Fin a × Fin b) => X p.1 p.2 := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have e (a b : ℕ) : (Measure.pi fun _ : Fin a × Fin b => gaussianReal 0 1) = (datalaw a b).map fun X p => X p.1 p.2 := by
    refine (Measure.pi_eq fun s hs => ?_).symm.symm
    rw [Measure.map_apply (q a b) (MeasurableSet.univ_pi hs)]
    have e : (fun (X : Fin a → Fin b → ℝ) (p : Fin a × Fin b) => X p.1 p.2) ⁻¹' Set.pi univ s = Set.pi univ fun i => Set.pi univ fun j => s (i, j) := by
      ext X; simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rw [e, datalaw, Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [gauss, Measure.pi_pi]
  have c (a b : ℕ) : Measurable fun (x : Fin a × Fin b → ℝ) (i : Fin a) (j : Fin b) => x (i, j) := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply _
  have back (a b : ℕ) : (Measure.pi fun _ : Fin a × Fin b => gaussianReal 0 1).map (fun x i j => x (i, j)) = datalaw a b := by
    rw [e a b, Measure.map_map (c a b) (q a b)]; exact Measure.map_id
  have mf : Measurable (fun (Y : Fin N → Fin n → ℝ) (l : Fin n) (k : Fin N) => Y k l) := measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun k => (measurable_pi_apply l).comp (measurable_pi_apply k)
  refine ⟨mf, ?_⟩
  have sw := (measurePreserving_piCongrLeft (fun _ : Fin n × Fin N => gaussianReal 0 1) (Equiv.prodComm (Fin N) (Fin n))).map_eq
  rw [← back N n, Measure.map_map mf (c N n), ← back n N, ← sw, Measure.map_map (c n N) (MeasurableEquiv.measurable _)]
  congr 1

theorem cols_law (N : ℕ) : MeasurePreserving (cols N) (noise (Fin n) (Fin d)) (datalaw n N) := by
  have ind : iIndepFun (fun k (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) => (ξ k).2) (noise (Fin n) (Fin d)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (gv (Fin d)).prod (gv (Fin n))) (X := fun _ x => x.2) fun _ => measurable_snd
  have ind' := ind.precomp (g := fun k : Fin N => (k : ℕ)) Fin.val_injective
  have m (k : Fin N) : Measurable fun ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) => (ξ k).2 := measurable_snd.comp (measurable_pi_apply _)
  have h := (iIndepFun_iff_map_fun_eq_pi_map fun k => (m k).aemeasurable).mp ind'
  have s (k : Fin N) : (noise (Fin n) (Fin d)).map (fun ξ => (ξ (k : ℕ)).2) = gauss (Fin n) := Access.Exposure.noise_snd (k : ℕ)
  simp only [s] at h
  have p : MeasurePreserving (fun (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (k : Fin N) => (ξ k).2) (noise (Fin n) (Fin d)) (datalaw N n) := ⟨measurable_pi_lambda _ m, h⟩
  exact (flip_law N n).comp p

/-- The rows of a combination of columns. -/
def tally (v : ℕ → Ev r) (K : Finset ℕ) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (l : Fin n) : Ev r := ∑ k ∈ K, (ξ k).2 l • v k

/-- The Gram matrix of a list. -/
def gram (v : ℕ → Ev r) (K : Finset ℕ) : Mt r := ∑ k ∈ K, vecMulVec (v k).ofLp (v k).ofLp

theorem gram_pos (v : ℕ → Ev r) (K : Finset ℕ) : (gram v K).PosSemidef := by
  unfold gram
  refine Finset.sum_induction _ _ (fun _ _ => PosSemidef.add) PosSemidef.zero fun k _ => ?_
  have := posSemidef_vecMulVec_self_star (v k).ofLp
  simpa using this

theorem gram_form (v : ℕ → Ev r) (K : Finset ℕ) (t : Ev r) : t.ofLp ⬝ᵥ gram v K *ᵥ t.ofLp = ∑ k ∈ K, ⟪v k, t⟫ ^ 2 := by
  unfold gram
  rw [sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ⟪v k, t⟫ = (v k).ofLp ⬝ᵥ t.ofLp := by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, e, smul_eq_mul, dotProduct_comm t.ofLp, sq]

theorem row_law (v : ℕ → Ev r) (K : Finset ℕ) {N : ℕ} (hK : K ⊆ Finset.range N) :
    (gauss (Fin N)).map (fun x => ∑ k ∈ K, (if h : k < N then x ⟨k, h⟩ else 0) • v k) = gau (gram v K) := by
  have m : Measurable fun x : Fin N → ℝ => ∑ k ∈ K, (if h : k < N then x ⟨k, h⟩ else 0) • v k := by
    refine Finset.measurable_sum _ fun k _ => ?_
    refine Measurable.smul_const ?_ _
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have : IsProbabilityMeasure ((gauss (Fin N)).map fun x => ∑ k ∈ K, (if h : k < N then x ⟨k, h⟩ else 0) • v k) := Measure.isProbabilityMeasure_map m.aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map m.aemeasurable (by fun_prop), charFun_multivariateGaussian (gram_pos v K)]
  set c : Fin N → ℝ := fun k => if (k : ℕ) ∈ K then ⟪v k, t⟫ else 0 with hc
  have e (x : Fin N → ℝ) : ⟪∑ k ∈ K, (if h : k < N then x ⟨k, h⟩ else 0) • v k, t⟫ = x ⬝ᵥ c := by
    rw [sum_inner, dotProduct, Finset.sum_fin_eq_sum_range, ← Finset.sum_subset hK]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp (hK hk)
      simp [this, hc, hk, inner_smul_left]
    · intro k hk nk
      simp [Finset.mem_range.mp hk, hc, nk]
  simp_rw [e]
  rw [char_gauss]
  have q : c ⬝ᵥ c = t.ofLp ⬝ᵥ gram v K *ᵥ t.ofLp := by
    rw [gram_form, dotProduct, Finset.sum_fin_eq_sum_range, ← Finset.sum_subset hK]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := Finset.mem_range.mp (hK hk)
      simp [this, hc, hk, sq]
    · intro k hk nk
      simp [Finset.mem_range.mp hk, hc, nk]
  rw [q]
  congr 1
  simp; ring

theorem tally_law (v : ℕ → Ev r) (K : Finset ℕ) : MeasurePreserving (tally v K) (noise (Fin n) (Fin d)) (Measure.pi fun _ : Fin n => gau (gram v K)) := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range K
  have m : Measurable fun x : Fin N → ℝ => ∑ k ∈ K, (if h : k < N then x ⟨k, h⟩ else 0) • v k := by
    refine Finset.measurable_sum _ fun k _ => ?_
    refine Measurable.smul_const ?_ _
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have p : MeasurePreserving (fun (X : Fin n → Fin N → ℝ) l => ∑ k ∈ K, (if h : k < N then X l ⟨k, h⟩ else 0) • v k) (datalaw n N) (Measure.pi fun _ : Fin n => gau (gram v K)) :=
    measurePreserving_pi _ _ fun _ => ⟨m, row_law v K hN⟩
  have h := p.comp (cols_law (d := d) N)
  convert h using 1
  funext ξ l
  refine Finset.sum_congr rfl fun k hk => ?_
  simp [cols, Finset.mem_range.mp (hN hk)]

theorem tally_split (v : ℕ → Ev r) {j N : ℕ} (h : j ≤ N) (ξ ζ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (l : Fin n) :
    tally v (Finset.range N) (glue j (ξ, ζ)) l = tally v (Finset.range j) ξ l + tally v (Finset.Ico j N) ζ l := by
  unfold tally
  rw [← Finset.sum_range_add_sum_Ico _ h]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [glue_lt (Finset.mem_range.mp hk)]
  · exact Finset.sum_congr rfl fun k hk => by rw [glue_ge (Finset.mem_Ico.mp hk).1]

theorem tally_meas (v : ℕ → Ev r) (K : Finset ℕ) : Measurable fun ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) => tally v K ξ := (tally_law v K).measurable

theorem gram_split (v : ℕ → Ev r) {j N : ℕ} (h : j ≤ N) (h1 : gram v (Finset.range N) = 1) : gram v (Finset.Ico j N) = 1 - gram v (Finset.range j) := by
  rw [← h1]; unfold gram; rw [← Finset.sum_range_add_sum_Ico _ h]; abel

/-- The conditional prediction from the first part of a Gaussian vector. -/
def guess (φ : Ev r → ℝ) (R : Mt r) (x : Ev r) : ℝ := ∫ g, φ (x + g) ∂gau (1 - R)

theorem guess_meas {φ : Ev r → ℝ} (mφ : Measurable φ) (R : Mt r) : Measurable (guess φ R) := by
  have : StronglyMeasurable (Function.uncurry fun (x g : Ev r) => φ (x + g)) := (mφ.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact this.integral_prod_right.measurable

theorem guess_le {φ : Ev r → ℝ} (hφ : ∀ x, |φ x| ≤ 1) (R : Mt r) (x : Ev r) : |guess φ R x| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := gau (1 - R)) (f := fun g => φ (x + g)) (C := 1) (Eventually.of_forall fun g => hφ _)
  simpa [guess] using this

theorem agree_guess (φ : Ev r → ℝ) (R : Mt r) : agree φ R = ∫ x, guess φ R x ^ 2 ∂gau R := rfl

/-- **The prediction constraint at a fixed frame.** The weights `b` are fixed before column `j`. -/
theorem probe_tail {φ : Ev r → ℝ} (mφ : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1) {v : ℕ → Ev r} {j N : ℕ} (hj : j ≤ N) (hv : gram v (Finset.range N) = 1)
    {b : (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) → Fin n → ℝ} (mb : Measurable b) (had : ∀ ξ ζ, (∀ l < j, ξ l = ζ l) → b ξ = b ζ) (hb : ∀ ξ, ∑ l, b ξ l ^ 2 ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) :
    (noise (Fin n) (Fin d)).real {ξ | √n * (√(agree φ (gram v (Finset.range j))) + ε) ≤ ∑ l, b ξ l * φ (tally v (Finset.range N) ξ l)} ≤ 2 * Real.exp (-(ε ^ 4 / 32 * n)) := by
  set R := gram v (Finset.range j) with hR
  set A := agree φ R with hA
  have A0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have mG := guess_meas mφ R
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have sq1 (x : Ev r) : guess φ R x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (guess_le hφ R x)
  have A1 : A ≤ 1 := by
    have := integral_mono_of_nonneg (μ := gau R) (f := fun x => guess φ R x ^ 2) (g := fun _ => (1:ℝ)) (Eventually.of_forall fun _ => sq_nonneg _) (integrable_const _) (Eventually.of_forall sq1)
    simpa [hA, agree_guess] using this
  -- the first part of the rows
  set E₁ : Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := {ξ | √n * (ε / 2) ≤ ∑ l, b ξ l * (φ (tally v (Finset.range N) ξ l) - guess φ R (tally v (Finset.range j) ξ l))} with hE₁
  set E₂ : Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) := {ξ | n * (ε ^ 2 / 4) ≤ ∑ l, (guess φ R (tally v (Finset.range j) ξ l) ^ 2 - A)} with hE₂
  have sub : {ξ | √n * (√A + ε) ≤ ∑ l, b ξ l * φ (tally v (Finset.range N) ξ l)} ⊆ E₁ ∪ E₂ := by
    intro ξ hξ
    by_contra out
    rw [mem_union, not_or] at out
    obtain ⟨o1, o2⟩ := out
    have o1' : ∑ l, b ξ l * (φ (tally v (Finset.range N) ξ l) - guess φ R (tally v (Finset.range j) ξ l)) < √n * (ε / 2) := not_le.mp o1
    have o2' : ∑ l, (guess φ R (tally v (Finset.range j) ξ l) ^ 2 - A) < n * (ε ^ 2 / 4) := not_le.mp o2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at o2'
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (b ξ) fun l => guess φ R (tally v (Finset.range j) ξ l)
    have s0 : 0 ≤ ∑ l, guess φ R (tally v (Finset.range j) ξ l) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have c2 : (∑ l, b ξ l * guess φ R (tally v (Finset.range j) ξ l)) ^ 2 ≤ n * (A + ε ^ 2 / 4) :=
      cs.trans ((mul_le_of_le_one_left s0 (hb ξ)).trans (by linarith))
    have c3 : ∑ l, b ξ l * guess φ R (tally v (Finset.range j) ξ l) ≤ √n * (√A + ε / 2) := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.mpr)
      rw [mul_pow, Real.sq_sqrt n0]
      refine c2.trans (mul_le_mul_of_nonneg_left ?_ n0)
      nlinarith [Real.sq_sqrt A0, Real.sqrt_nonneg A]
    have key : ∑ l, b ξ l * φ (tally v (Finset.range N) ξ l) = ∑ l, b ξ l * (φ (tally v (Finset.range N) ξ l) - guess φ R (tally v (Finset.range j) ξ l)) + ∑ l, b ξ l * guess φ R (tally v (Finset.range j) ξ l) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    have := key ▸ (show √n * (√A + ε) ≤ ∑ l, b ξ l * φ (tally v (Finset.range N) ξ l) from hξ)
    linarith
  have mT (K : Finset ℕ) (l : Fin n) : Measurable fun ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ) => tally v K ξ l := (measurable_pi_apply l).comp (tally_meas v K)
  have b₁ : (noise (Fin n) (Fin d)).real E₁ ≤ Real.exp (-(ε ^ 4 / 32 * n)) := by
    have mE : MeasurableSet E₁ := measurableSet_le measurable_const (Finset.measurable_sum _ fun l _ => ((measurable_pi_apply l).comp mb).mul ((mφ.comp (mT _ l)).sub (mG.comp (mT _ l))))
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (measure_glue_le _ j mE fun ξ => ?_)
    set x := fun l => tally v (Finset.range j) ξ l with hx
    set F : Fin n → Ev r → ℝ := fun l g => b ξ l * (φ (x l + g) - guess φ R (x l)) with hF
    have mF (l) : Measurable (F l) := ((mφ.comp (measurable_const.add measurable_id)).sub_const _).const_mul _
    have e : {ζ | glue j (ξ, ζ) ∈ E₁} = tally v (Finset.Ico j N) ⁻¹' {w | √n * (ε / 2) ≤ ∑ l, F l (w l)} := by
      ext ζ
      have b' : b (glue j (ξ, ζ)) = b ξ := had _ _ fun l hl => glue_lt hl _
      have p (l) : tally v (Finset.range j) (glue j (ξ, ζ)) l = x l := by
        have := tally_split v (le_refl j) ξ ζ l
        rw [this]; simp [tally, hx]
      simp only [hE₁, mem_ofPred_eq, mem_preimage, b', p, tally_split v hj, hF, hx]
    have mS : MeasurableSet {w : Fin n → Ev r | √n * (ε / 2) ≤ ∑ l, F l (w l)} := measurableSet_le measurable_const (Finset.measurable_sum _ fun l _ => (mF l).comp (measurable_pi_apply l))
    have law := tally_law (n := n) (d := d) v (Finset.Ico j N)
    rw [gram_split v hj hv, ← hR] at law
    change noise (Fin n) (Fin d) _ ≤ _
    rw [e, law.measure_preimage mS.nullMeasurableSet]
    have h := hoeff (gau (1 - R)) mF (a := fun l => 2 * |b ξ l|) (B := 4) (t := √n * (ε / 2)) (fun l g => ?_) (fun l => ?_) ?_ (by positivity)
    · refine (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))))
      rw [mul_pow, Real.sq_sqrt n0]
      have : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le h1 (by norm_num)
      nlinarith
    · simp only [hF, abs_mul]
      rw [mul_comm 2]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have := (abs_sub _ _).trans (add_le_add (hφ (x l + g)) (guess_le hφ R (x l)))
      linarith
    · have i : Integrable (fun g => φ (x l + g)) (gau (1 - R)) := Integrable.of_bound ((mφ.comp (measurable_const.add measurable_id)).aestronglyMeasurable) 1 (Eventually.of_forall fun g => hφ _)
      simp only [hF]
      rw [integral_const_mul, integral_sub i (integrable_const _)]
      simp [guess]
    · have : ∑ l, (2 * |b ξ l|) ^ 2 = 4 * ∑ l, b ξ l ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]; norm_num
      rw [this]; linarith [hb ξ]
  have b₂ : (noise (Fin n) (Fin d)).real E₂ ≤ Real.exp (-(ε ^ 4 / 32 * n)) := by
    set F : Fin n → Ev r → ℝ := fun _ x => guess φ R x ^ 2 - A with hF
    have mF (l) : Measurable (F l) := (mG.pow_const 2).sub_const _
    have mS : MeasurableSet {w : Fin n → Ev r | n * (ε ^ 2 / 4) ≤ ∑ l, F l (w l)} := measurableSet_le measurable_const (Finset.measurable_sum _ fun l _ => (mF l).comp (measurable_pi_apply l))
    have law := tally_law (n := n) (d := d) v (Finset.range j)
    rw [← hR] at law
    have e : E₂ = tally v (Finset.range j) ⁻¹' {w | n * (ε ^ 2 / 4) ≤ ∑ l, F l (w l)} := rfl
    rw [e, measureReal_def, law.measure_preimage mS.nullMeasurableSet]
    rcases Nat.eq_zero_or_pos n with z | n1
    · subst z; simp
    have n1' : (0:ℝ) < n := Nat.cast_pos.mpr n1
    refine (hoeff (gau R) mF (a := fun _ => 1) (B := n) (fun l g => ?_) (fun l => ?_) (by simp) (by positivity)).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    · rw [abs_le]; constructor <;> simp only [hF] <;> linarith [sq1 g, sq_nonneg (guess φ R g)]
    · have i : Integrable (fun g => guess φ R g ^ 2) (gau R) := Integrable.of_bound (mG.pow_const 2).aestronglyMeasurable 1 (Eventually.of_forall fun g => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq1 g)
      simp only [hF]
      rw [integral_sub i (integrable_const _)]
      simp [hA, agree_guess]
    · rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  linarith
end GaussianCenters
#print axioms GaussianCenters.probe_tail
