import FivePerfect
/-! **Soft rows.** The ideal row stays nearly ideal when the winner is replaced by its Lipschitz approximation, and
then depends on the Gaussian columns in a Lipschitz way. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type*} [MeasurableSpace Y]

section stray
variable (ψ ψ' : ℕ → Ev r → Ev r) (v z c : ℕ → Ev r) (s : ℕ → ℝ) (w : Y → Ev r) (N : Y → ℕ → ℝ)

/-- Growth of a perturbation. -/
def amp (z c : ℕ → Ev r) : ℕ → ℝ
  | 0 => 0
  | j + 1 => amp z c j + ‖c j‖ * (1 + amp z c j) * ‖z j‖

theorem amp_nonneg (j : ℕ) : 0 ≤ amp z c j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => unfold amp; positivity

theorem told_stray (j : ℕ) (y : Y) (x x' : ℕ → ℝ) :
    ‖told ψ v z c s w N j y x - told ψ' v z c s w N j y x'‖ ≤ amp z c j * ∑ i ∈ Finset.range j, ‖ψ i (head v i x) - ψ' i (head v i x')‖ ∧
    |die ψ v z c s w N j y x - die ψ' v z c s w N j y x'| ≤ ‖c j‖ * (1 + amp z c j) * ∑ i ∈ Finset.range (j + 1), ‖ψ i (head v i x) - ψ' i (head v i x')‖ := by
  have st (j) (h : ‖told ψ v z c s w N j y x - told ψ' v z c s w N j y x'‖ ≤ amp z c j * ∑ i ∈ Finset.range j, ‖ψ i (head v i x) - ψ' i (head v i x')‖) :
      |die ψ v z c s w N j y x - die ψ' v z c s w N j y x'| ≤ ‖c j‖ * (1 + amp z c j) * ∑ i ∈ Finset.range (j + 1), ‖ψ i (head v i x) - ψ' i (head v i x')‖ := by
    have e1 : die ψ v z c s w N j y x - die ψ' v z c s w N j y x' = ⟪c j, (ψ j (head v j x) - ψ' j (head v j x')) - (told ψ v z c s w N j y x - told ψ' v z c s w N j y x')⟫ := by
      unfold die; simp only [inner_sub_right, inner_add_right]; ring
    rw [e1]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [Finset.sum_range_succ]
    have a := amp_nonneg z c j
    have b : 0 ≤ ∑ i ∈ Finset.range j, ‖ψ i (head v i x) - ψ' i (head v i x')‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    nlinarith [norm_nonneg (ψ j (head v j x) - ψ' j (head v j x')), mul_nonneg a (norm_nonneg (ψ j (head v j x) - ψ' j (head v j x')))]
  have t : ‖told ψ v z c s w N j y x - told ψ' v z c s w N j y x'‖ ≤ amp z c j * ∑ i ∈ Finset.range j, ‖ψ i (head v i x) - ψ' i (head v i x')‖ := by
    induction j with
    | zero => simp [told, amp]
    | succ j ih =>
      rw [told_succ, told_succ, add_sub_add_comm, ← sub_smul]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      have b := mul_le_mul_of_nonneg_right (st j ih) (norm_nonneg (z j))
      have a := amp_nonneg z c j
      have k : ∑ i ∈ Finset.range j, ‖ψ i (head v i x) - ψ' i (head v i x')‖ ≤ ∑ i ∈ Finset.range (j + 1), ‖ψ i (head v i x) - ψ' i (head v i x')‖ := by
        rw [Finset.sum_range_succ]; linarith [norm_nonneg (ψ j (head v j x) - ψ' j (head v j x'))]
      have k' := mul_le_mul_of_nonneg_left k a
      unfold amp
      linarith
  exact ⟨t, st j t⟩

/-- A bound for all variables. -/
def cap (z c : ℕ → Ev r) (s : ℕ → ℝ) (B : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => cap z c s B j + (‖c j‖ * (1 + B + cap z c s B j) + |s j|) * ‖z j‖

theorem die_cap {ν : Measure Y} {L : Mt r} {B : ℝ} (hw : Seeds ν w N L B) (B0 : 0 ≤ B) (bψ : ∀ j x, ‖ψ j x‖ ≤ 1) (j : ℕ) (y : Y) (x : ℕ → ℝ) :
    0 ≤ cap z c s B j ∧ |die ψ v z c s w N j y x| ≤ ‖c j‖ * (1 + B + cap z c s B j) + |s j| := by
  have n1 (j) : |N y j| = 1 := by
    have := hw.sN y j
    rw [← sq_abs] at this
    nlinarith [abs_nonneg (N y j)]
  have st (j) (h : ‖told ψ v z c s w N j y x‖ ≤ cap z c s B j) : |die ψ v z c s w N j y x| ≤ ‖c j‖ * (1 + B + cap z c s B j) + |s j| := by
    unfold die
    refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (by rw [abs_mul, n1, mul_one]))
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (bψ _ _) (hw.bw _))) h)
  have t : 0 ≤ cap z c s B j ∧ ‖told ψ v z c s w N j y x‖ ≤ cap z c s B j := by
    induction j with
    | zero => simp [told, cap]
    | succ j ih =>
      have c0 := ih.1
      refine ⟨by unfold cap; positivity, ?_⟩
      rw [told_succ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
      unfold cap
      exact add_le_add ih.2 (mul_le_mul_of_nonneg_right (st j ih.2) (norm_nonneg _))
  exact ⟨t.1, st j t.2⟩
end stray

/-- The conditional mean of the approximation. -/
def peek (h : Simplex r e) (σ : ℝ) (R : Mt r) (x : Ev r) : Ev r := ∫ g, soft h σ (x + g) ∂gau (1 - R)

section peek
variable (h : Simplex r e) {σ : ℝ} (hσ : 0 < σ)
include hσ

theorem soft_cont : Continuous (soft h σ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(r + 1) * (2 / σ), by positivity⟩) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]; exact soft_lip h hσ x y

theorem soft_int (R : Mt r) (x : Ev r) : Integrable (fun g => soft h σ (x + g)) (gau R) :=
  Integrable.of_bound ((soft_cont h hσ).comp (by fun_prop)).aestronglyMeasurable 1 (Eventually.of_forall fun g => soft_norm h hσ _)

theorem peek_norm (R : Mt r) (x : Ev r) : ‖peek h σ R x‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := gau (1 - R)) (f := fun g => soft h σ (x + g)) (C := 1) (Eventually.of_forall fun g => soft_norm h hσ _)
  simpa [peek] using this

theorem peek_lip (R : Mt r) (x y : Ev r) : ‖peek h σ R x - peek h σ R y‖ ≤ (r + 1) * (2 / σ) * ‖x - y‖ := by
  unfold peek
  rw [← integral_sub (soft_int h hσ _ x) (soft_int h hσ _ y)]
  have := norm_integral_le_of_norm_le_const (μ := gau (1 - R)) (f := fun g => soft h σ (x + g) - soft h σ (y + g)) (C := (r + 1) * (2 / σ) * ‖x - y‖) (Eventually.of_forall fun g => by
    have := soft_lip h hσ (x + g) (y + g)
    rwa [add_sub_add_right_eq_sub] at this)
  simpa using this

theorem peek_meas (R : Mt r) : Measurable (peek h σ R) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨(r + 1) * (2 / σ), by positivity⟩) fun x y => ?_).continuous.measurable
  rw [dist_eq_norm, dist_eq_norm]; exact peek_lip h hσ R x y

/-- The mean error of the conditional means. -/
theorem peek_near {v : ℕ → Ev r} (hv : gram v (Finset.range p) = 1) {j : ℕ} (hj : j ≤ p) :
    ∫ x, ‖look e (gram v (Finset.range j)) (head v j (pick x)) - peek h σ (gram v (Finset.range j)) (head v j (pick x))‖ ∂gauss (Fin p) ≤ ∫ x, blur h σ x ∂gau (1 : Mt r) := by
  set R := gram v (Finset.range j) with hR
  have R0 : 0 ≤ R := (gram_pos v _).nonneg
  have R1 : R ≤ 1 := hv ▸ gram_mono v hj
  have mb : Mild 1 (blur h σ) := ⟨(blur_cont h hσ).measurable, fun x => by
    have := blur_mem h hσ x
    rw [abs_of_nonneg this.1]; linarith [this.2, norm_nonneg x]⟩
  have sp := gau_twice R0 R1 (mb.int 1)
  have m : Measurable fun x => ‖look e R x - peek h σ R x‖ := (look_meas.sub (peek_meas h hσ R)).norm
  have im := integral_map (μ := gauss (Fin p)) (pick_meas v (Finset.range j)).aemeasurable (f := fun x => ‖look e R x - peek h σ R x‖) m.aestronglyMeasurable
  rw [pick_law v (p := p) (Finset.range_subset_range.mpr hj)] at im
  change ∫ x, ‖look e R (∑ k ∈ Finset.range j, pick x k • v k) - peek h σ R (∑ k ∈ Finset.range j, pick x k • v k)‖ ∂gauss (Fin p) ≤ _
  rw [← im, ← sp.2]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) sp.1.integral_prod_left (Eventually.of_forall fun x => ?_)
  change ‖look e R x - peek h σ R x‖ ≤ ∫ g, blur h σ (x + g) ∂gau (1 - R)
  unfold look peek
  rw [← integral_sub (win_int h _ x) (soft_int h hσ _ x)]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun g => soft_near h hσ _)))
end peek

/-- **Soft rows are nearly ideal.** -/
theorem rehearse (h : Simplex r e) {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {B : ℝ} (hw : Seeds ν w N L B) (B0 : 0 ≤ B) {v z : ℕ → Ev r} (f : Feasible e p L v z) {η : ℝ} (hη : 0 < η) :
    ∃ (c : ℕ → Ev r) (s : ℕ → ℝ) (σ : ℝ), 0 < σ ∧
    (∀ i < p, ∀ j < p, |∫ q, die (fun j => peek h σ (gram v (Finset.range j))) v z c s w N i q.1 (pick q.2) * die (fun j => peek h σ (gram v (Finset.range j))) v z c s w N j q.1 (pick q.2) ∂ν.prod (gauss (Fin p)) - if i = j then 1 else 0| ≤ η) ∧
    ∀ i < p, ∀ a : Ev r, |∫ q, die (fun j => peek h σ (gram v (Finset.range j))) v z c s w N i q.1 (pick q.2) * (⟪a, win e (head v p (pick q.2))⟫ + ⟪a, w q.1⟫) ∂ν.prod (gauss (Fin p)) - ⟪a, z i⟫| ≤ η * ‖a‖ := by
  obtain ⟨c, s, i1, i2⟩ := ideal h hw f
  set M := ∑ j ∈ Finset.range p, (‖c j‖ * (1 + B + cap z c s B j) + |s j|) with hM
  set A := ∑ j ∈ Finset.range p, ‖c j‖ * (1 + amp z c j) * p with hA
  set ψ : ℕ → Ev r → Ev r := fun j => look e (gram v (Finset.range j)) with hψ
  have bψ (j x) : ‖ψ j x‖ ≤ 1 := look_norm h _ x
  have H0 (j) : 0 ≤ ‖c j‖ * (1 + B + cap z c s B j) + |s j| := by
    obtain ⟨y⟩ := ν.nonempty_of_neZero
    exact (abs_nonneg _).trans (die_cap ψ v z c s w N hw B0 bψ j y 0).2
  have A0 : 0 ≤ A := Finset.sum_nonneg fun j _ => by have := amp_nonneg z c j; positivity
  have M0 : 0 ≤ M := Finset.sum_nonneg fun j _ => H0 j
  have Hle {j} (hj : j < p) : ‖c j‖ * (1 + B + cap z c s B j) + |s j| ≤ M := Finset.single_le_sum (f := fun j => ‖c j‖ * (1 + B + cap z c s B j) + |s j|) (fun j _ => H0 j) (Finset.mem_range.mpr hj)
  have Ale {j} (hj : j < p) : ‖c j‖ * (1 + amp z c j) * p ≤ A := Finset.single_le_sum (f := fun j => ‖c j‖ * (1 + amp z c j) * p) (fun j _ => by have := amp_nonneg z c j; positivity) (Finset.mem_range.mpr hj)
  obtain ⟨σ, hσ, hb⟩ := blur_small h (show 0 < η / (2 * M * A + A * (1 + B) + 1) by positivity)
  set β := ∫ x, blur h σ x ∂gau (1 : Mt r) with hβ
  have β0 : 0 ≤ β := integral_nonneg fun x => (blur_mem h hσ x).1
  rw [le_div_iff₀ (by positivity)] at hb
  have b1 : 2 * M * (A * β) ≤ η := by nlinarith [mul_nonneg β0 (mul_nonneg A0 (by linarith : (0:ℝ) ≤ 1 + B))]
  have b2 : A * β * (1 + B) ≤ η := by nlinarith [mul_nonneg β0 (mul_nonneg M0 A0)]
  refine ⟨c, s, σ, hσ, ?_⟩
  set ψ' : ℕ → Ev r → Ev r := fun j => peek h σ (gram v (Finset.range j)) with hψ'
  have bψ' (j x) : ‖ψ' j x‖ ≤ 1 := peek_norm h hσ _ x
  have mψ (j) : Measurable (ψ j) := look_meas
  have mψ' (j) : Measurable (ψ' j) := peek_meas h hσ _
  set μ := ν.prod (gauss (Fin p)) with hμ
  set D : ℕ → Y × (Fin p → ℝ) → ℝ := fun i q => die ψ v z c s w N i q.1 (pick q.2) with hD
  set D' : ℕ → Y × (Fin p → ℝ) → ℝ := fun i q => die ψ' v z c s w N i q.1 (pick q.2) with hD'
  have nD (j) : Nice (D j) := (die_nice v z c s hw mψ bψ j).1
  have nD' (j) : Nice (D' j) := (die_nice v z c s hw mψ' bψ' j).1
  have kD {j} (hj : j < p) (q) : |D j q| ≤ M := (die_cap ψ v z c s w N hw B0 bψ j q.1 _).2.trans (Hle hj)
  have kD' {j} (hj : j < p) (q) : |D' j q| ≤ M := (die_cap ψ' v z c s w N hw B0 bψ' j q.1 _).2.trans (Hle hj)
  have near {j} (hj : j < p) : ∫ q, |D' j q - D j q| ∂μ ≤ A * β := by
    have nε (i) : Nice fun q : Y × (Fin p → ℝ) => ‖ψ i (head v i (pick q.2)) - ψ' i (head v i (pick q.2))‖ := ⟨(((mψ i).comp ((head_meas v i).comp measurable_snd)).sub ((mψ' i).comp ((head_meas v i).comp measurable_snd))).norm, 1 + 1, fun q => by
      rw [abs_norm]; exact (norm_sub_le _ _).trans (add_le_add (bψ _ _) (bψ' _ _))⟩
    have p1 (q) : |D' j q - D j q| ≤ ‖c j‖ * (1 + amp z c j) * ∑ i ∈ Finset.range (j + 1), ‖ψ i (head v i (pick q.2)) - ψ' i (head v i (pick q.2))‖ := by
      rw [abs_sub_comm]; exact (told_stray ψ ψ' v z c s w N j q.1 (pick q.2) (pick q.2)).2
    have am := amp_nonneg z c j
    refine (integral_mono (((nD' j).sub (nD j)).int μ).abs (((Nice.sum _ fun i _ => nε i).int μ).const_mul _) p1).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (nε i).int μ]
    have p2 (i) (hi : i ∈ Finset.range (j + 1)) : ∫ q, ‖ψ i (head v i (pick q.2)) - ψ' i (head v i (pick q.2))‖ ∂μ ≤ β := by
      rw [hμ, integral_prod _ ((nε i).int _)]
      simp only [integral_const, probReal_univ, one_smul]
      exact peek_near h hσ f.frame (by have := Finset.mem_range.mp hi; omega)
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum p2) (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (Ale hj)) β0
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (by positivity)
  refine ⟨fun i hi j hj => ?_, fun i hi a => ?_⟩
  · rw [← i1 i hi j hj, ← integral_sub (((nD' i).mul (nD' j)).int μ) (((nD i).mul (nD j)).int μ)]
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ b1)
    have p1 (q) : |D' i q * D' j q - D i q * D j q| ≤ M * |D' i q - D i q| + M * |D' j q - D j q| := by
      rw [show D' i q * D' j q - D i q * D j q = (D' i q - D i q) * D' j q + D i q * (D' j q - D j q) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (kD' hj q) (abs_nonneg _)
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (kD hi q) (abs_nonneg _)
    have n1 (j) : Integrable (fun q => |D' j q - D j q|) μ := (((nD' j).sub (nD j)).int μ).abs
    refine (integral_mono ((((nD' i).mul (nD' j)).sub ((nD i).mul (nD j))).int μ).abs (((n1 i).const_mul M).add ((n1 j).const_mul M)) p1).trans ?_
    change ∫ q, (M * |D' i q - D i q| + M * |D' j q - D j q|) ∂μ ≤ _
    rw [integral_add ((n1 i).const_mul M) ((n1 j).const_mul M), integral_const_mul, integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left (near hi) M0, mul_le_mul_of_nonneg_left (near hj) M0]
  · set T : Y × (Fin p → ℝ) → ℝ := fun q => ⟪a, win e (head v p (pick q.2))⟫ + ⟪a, w q.1⟫ with hT
    have T1 (q) : |T q| ≤ ‖a‖ * (1 + B) := by
      refine (abs_add_le _ _).trans ?_
      rw [mul_add, mul_one]
      exact add_le_add (ballot_le h a _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hw.bw _) (norm_nonneg _)))
    have nT : Nice T := ⟨(measurable_const.inner (win_meas.comp ((head_meas v p).comp measurable_snd))).add (measurable_const.inner (hw.mw.comp measurable_fst)), _, T1⟩
    rw [← i2 i hi a]
    change |∫ q, D' i q * T q ∂μ - ∫ q, D i q * T q ∂μ| ≤ _
    rw [← integral_sub (((nD' i).mul nT).int μ) (((nD i).mul nT).int μ)]
    have p1 (q) : |D' i q * T q - D i q * T q| ≤ ‖a‖ * (1 + B) * |D' i q - D i q| := by
      rw [← sub_mul, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (T1 q) (abs_nonneg _)
    have n1 : Integrable (fun q => |D' i q - D i q|) μ := (((nD' i).sub (nD i)).int μ).abs
    refine (abs_integral_le_integral_abs).trans ((integral_mono ((((nD' i).mul nT).sub ((nD i).mul nT)).int μ).abs (n1.const_mul _) p1).trans ?_)
    rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left (near hi) (show 0 ≤ ‖a‖ * (1 + B) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left b2 (norm_nonneg a)]
end GaussianCenters
#print axioms GaussianCenters.rehearse
