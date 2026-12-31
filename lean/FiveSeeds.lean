import FiveAttain
/-! **Marks exist**: signs give marks with any given second moment, and any marks can be completed by independent signs. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-- A fair coin. -/
def fairbit : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure fairbit := ⟨by simp [fairbit, ENNReal.inv_two_add_inv_two]⟩

theorem fairbit_not : fairbit.map Bool.not = fairbit := by
  have m : Measurable Bool.not := measurable_of_countable _
  unfold fairbit
  rw [Measure.map_add _ _ m, Measure.map_smul, Measure.map_smul, Measure.map_dirac' m, Measure.map_dirac' m, add_comm]; rfl

/-- Independent coins. -/
def tosses : Measure (ℕ → Bool) := Measure.infinitePi fun _ => fairbit

instance : IsProbabilityMeasure tosses := by unfold tosses; infer_instance

/-- Turn one coin. -/
def turnover (i : ℕ) (y : ℕ → Bool) : ℕ → Bool := Function.update y i (!y i)

theorem turnover_law (i : ℕ) : MeasurePreserving (turnover i) tosses tosses := by
  have m : Measurable (turnover i) := measurable_pi_iff.2 fun k => by
    unfold turnover
    by_cases h : k = i
    · subst h; simp only [Function.update_self]; exact (measurable_of_countable Bool.not).comp (measurable_pi_apply k)
    · simp only [Function.update_of_ne h]; exact measurable_pi_apply k
  refine ⟨m, ?_⟩
  unfold tosses
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply m (MeasurableSet.pi s.countable_toSet fun k _ => ht k)]
  have e : turnover i ⁻¹' (Set.pi s t) = Set.pi s fun k => if k = i then Bool.not ⁻¹' t k else t k := by
    ext y
    simp only [mem_preimage, Set.mem_pi, turnover]
    refine forall₂_congr fun k _ => ?_
    by_cases h : k = i
    · subst h; simp
    · simp [h]
  rw [e, Measure.infinitePi_pi _ fun k _ => by split_ifs; exacts [(measurable_of_countable Bool.not) (ht k), ht k]]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs
  · rw [← Measure.map_apply (measurable_of_countable Bool.not) (ht k), fairbit_not]
  · rfl

/-- The sign of a coin. -/
def signum (b : Bool) : ℝ := if b then 1 else -1

theorem signum_sq (b : Bool) : signum b ^ 2 = 1 := by cases b <;> simp [signum]
theorem signum_not (b : Bool) : signum (!b) = -signum b := by cases b <;> simp [signum]
theorem signum_abs (b : Bool) : |signum b| = 1 := by cases b <;> simp [signum]
theorem signum_meas (i : ℕ) : Measurable fun y : ℕ → Bool => signum (y i) := (measurable_of_countable signum).comp (measurable_pi_apply i)

theorem signum_null (i : ℕ) {f : (ℕ → Bool) → ℝ} (hf : Measurable f) (h : ∀ y, f (turnover i y) = f y) : ∫ y, signum (y i) * f y ∂tosses = 0 := by
  have m := turnover_law i
  have a : ∫ y, signum (y i) * f y ∂tosses = ∫ y, -(signum (y i) * f y) ∂tosses := by
    have im := integral_map (μ := tosses) m.measurable.aemeasurable (f := fun y => signum (y i) * f y) ((signum_meas i).mul hf).aestronglyMeasurable
    rw [m.map_eq] at im
    rw [im]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change signum (turnover i y i) * f (turnover i y) = _
    rw [h, turnover, Function.update_self, signum_not]; ring
  rw [integral_neg] at a
  linarith

theorem signum_pair (i j : ℕ) : ∫ y, signum (y i) * signum (y j) ∂tosses = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; simp [← sq, signum_sq]
  · exact signum_null i (signum_meas j) fun y => by rw [turnover, Function.update_of_ne (Ne.symm h)]

theorem signum_mean (i : ℕ) : ∫ y, signum (y i) ∂tosses = 0 := by simpa using signum_null i (f := fun _ => 1) measurable_const fun _ => rfl

/-- **Marks with a given second moment.** -/
theorem marks_exist {L : Mt r} (hL : L.PosSemidef) : ∃ (w : (ℕ → Bool) → Ev r) (β : ℝ), Measurable w ∧ (∀ y, ‖w y‖ ≤ β) ∧ (∀ a : Ev r, ∫ y, ⟪a, w y⟫ ∂tosses = 0) ∧
    ∀ a b : Ev r, ∫ y, ⟪a, w y⟫ * ⟪b, w y⟫ ∂tosses = a.ofLp ⬝ᵥ L *ᵥ b.ofLp := by
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hL.nonneg
  let u : Fin r → Ev r := fun i => toLp 2 (S i)
  let w : (ℕ → Bool) → Ev r := fun y => ∑ i : Fin r, signum (y i) • u i
  have iw (a : Ev r) (y) : ⟪a, w y⟫ = ∑ i : Fin r, signum (y i) * ⟪a, u i⟫ := by
    simp only [w, inner_sum, inner_smul_right]
  have bd {f : (ℕ → Bool) → ℝ} (hf : Measurable f) {M : ℝ} (h : ∀ y, |f y| ≤ M) : Integrable f tosses := Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall h)
  refine ⟨w, ∑ i : Fin r, ‖u i‖, Finset.measurable_sum _ fun i _ => (signum_meas i).smul_const _, fun y => ?_, fun a => ?_, fun a b => ?_⟩
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, signum_abs, one_mul]
  · simp only [iw]
    have ii (i : Fin r) : Integrable (fun y : ℕ → Bool => signum (y i) * ⟪a, u i⟫) tosses := (bd (signum_meas i) (M := 1) fun y => (signum_abs _).le).mul_const _
    rw [integral_finsetSum _ fun i _ => ii i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, signum_mean, zero_mul]
  · have e (y) : ⟪a, w y⟫ * ⟪b, w y⟫ = ∑ i : Fin r, ∑ j : Fin r, signum (y i) * signum (y j) * (⟪a, u i⟫ * ⟪b, u j⟫) := by
      rw [iw, iw, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have ij (i j : Fin r) : Integrable (fun y : ℕ → Bool => signum (y i) * signum (y j) * (⟪a, u i⟫ * ⟪b, u j⟫)) tosses :=
      (bd ((signum_meas i).mul (signum_meas j)) (M := 1) fun y => by change |signum (y i) * signum (y j)| ≤ 1; rw [abs_mul, signum_abs, signum_abs, one_mul]).mul_const _
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ij i j]
    have s (i : Fin r) : ∫ y : ℕ → Bool, ∑ j : Fin r, signum (y i) * signum (y j) * (⟪a, u i⟫ * ⟪b, u j⟫) ∂tosses = ⟪a, u i⟫ * ⟪b, u i⟫ := by
      rw [integral_finsetSum _ fun j _ => ij i j, Finset.sum_eq_single i]
      · rw [integral_mul_const, signum_pair, if_pos rfl, one_mul]
      · intro j _ hj
        rw [integral_mul_const, signum_pair, if_neg fun k => hj (Fin.ext k.symm), zero_mul]
      · simp
    rw [Finset.sum_congr rfl fun i _ => s i, hS, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    have k (x : Ev r) : ⟪x, u i⟫ = (S *ᵥ x.ofLp) i := by simp [u, PiLp.inner_apply, mulVec, dotProduct]
    rw [k, k]

/-- **Any marks, completed by independent signs.** -/
theorem seeds_of {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {w : Y → Ev r} {L : Mt r} {β : ℝ} (mw : Measurable w) (bw : ∀ y, ‖w y‖ ≤ β) (cen : ∀ a : Ev r, ∫ y, ⟪a, w y⟫ ∂ν = 0)
    (cov : ∀ a b : Ev r, ∫ y, ⟪a, w y⟫ * ⟪b, w y⟫ ∂ν = a.ofLp ⬝ᵥ L *ᵥ b.ofLp) : Seeds (ν.prod tosses) (fun q => w q.1) (fun q j => signum (q.2 j)) L β where
  mw := mw.comp measurable_fst
  mN j := (signum_meas j).comp measurable_snd
  bw q := bw q.1
  sN q j := signum_sq _
  cen a := by rw [← cen a]; exact integral_fun_fst (μ := ν) (ν := tosses) (fun y => ⟪a, w y⟫) |>.trans (by simp)
  cov a b := by rw [← cov a b]; exact integral_fun_fst (μ := ν) (ν := tosses) (fun y => ⟪a, w y⟫ * ⟪b, w y⟫) |>.trans (by simp)
  flip j := ⟨Prod.map id (turnover j), (MeasurePreserving.id ν).prod (turnover_law j), fun _ => rfl, fun q i hi => by simp [turnover, Function.update_of_ne hi], fun q => by simp [turnover, signum_not]⟩

theorem seeds_exist {L : Mt r} (hL : L.PosSemidef) : ∃ (w : (ℕ → Bool) × (ℕ → Bool) → Ev r) (β : ℝ), Seeds (tosses.prod tosses) w (fun q j => signum (q.2 j)) L β := by
  obtain ⟨w, β, a, b, c, d⟩ := marks_exist hL
  exact ⟨_, β, seeds_of a b c d⟩
end GaussianCenters
#print axioms GaussianCenters.seeds_exist
