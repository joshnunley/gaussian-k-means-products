import FiveReached
/-! **Reading the columns.** With one product per coordinate the data matrix is known, and a measurable choice attains the best score. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r n d : ℕ} {e : Fin (r + 1) → Ev r}

theorem sitescore_cont (X : Fin n → Fin d → ℝ) : Continuous (sitescore e X) := by
  have a (l : Fin n) : Continuous fun A : Fin (r + 1) → Ev d => worth A (X l) := by
    unfold worth
    refine Continuous.finset_sup'_apply _ fun j _ => ?_
    unfold dotProduct
    fun_prop
  unfold sitescore value
  exact (((continuous_finsetSum _ fun l _ => a l).const_mul _).sub continuous_const).div_const _

theorem sitescore_meas (A : Fin (r + 1) → Ev d) : Measurable fun X : Fin n → Fin d → ℝ => sitescore e X A := by
  have a (l : Fin n) : Measurable fun X : Fin n → Fin d → ℝ => worth A (X l) := by
    have e : (fun X : Fin n → Fin d → ℝ => worth A (X l)) = Finset.univ.sup' Finset.univ_nonempty fun j (X : Fin n → Fin d → ℝ) => X l ⬝ᵥ (A j).ofLp - ‖A j‖ ^ 2 / 2 := by
      funext X; rw [Finset.sup'_apply]; rfl
    rw [e]
    refine Finset.measurable_sup' _ fun j _ => ?_
    unfold dotProduct
    fun_prop
  unfold sitescore value
  exact (((Finset.measurable_fun_sum _ fun l _ => a l).const_mul _).sub_const _).div_const _

/-- A countable dense family of site tuples. -/
def thick (r d : ℕ) : ℕ → Fin (r + 1) → Ev d := TopologicalSpace.denseSeq _

theorem thick_near (h : Simplex r e) {ε : ℝ} (hε : 0 < ε) (X : Fin n → Fin d → ℝ) : ∃ i, ∀ j, sitescore e X (thick r d j) ≤ sitescore e X (thick r d i) + ε := by
  have b : BddAbove (range fun j => sitescore e X (thick r d j)) := (score_bound h X).mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show (⨆ j, sitescore e X (thick r d j)) - ε < ⨆ j, sitescore e X (thick r d j) by linarith)
  exact ⟨i, fun j => by have := le_ciSup b j; linarith⟩

open Classical in
/-- The first member of the family that is optimal up to `ε`. -/
def elect (h : Simplex r e) {ε : ℝ} (hε : 0 < ε) (X : Fin n → Fin d → ℝ) : Fin (r + 1) → Ev d := thick r d (Nat.find (thick_near h hε X))

theorem elect_meas (h : Simplex r e) {ε : ℝ} (hε : 0 < ε) : Measurable (elect (n := n) (d := d) h hε) := by
  classical
  refine Measurable.find (f := fun i (_ : Fin n → Fin d → ℝ) => thick r d i) (fun _ => measurable_const) (fun i => ?_) (thick_near h hε)
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (sitescore_meas _) ((sitescore_meas _).add_const _)

theorem elect_near (h : Simplex r e) {ε : ℝ} (hε : 0 < ε) (X : Fin n → Fin d → ℝ) : |topscore e X - sitescore e X (elect h hε X)| ≤ ε := by
  classical
  have a : ∀ A, sitescore e X A ≤ sitescore e X (elect h hε X) + ε := fun A =>
    (TopologicalSpace.denseRange_denseSeq (Fin (r + 1) → Ev d)).induction_on A (isClosed_le (sitescore_cont X) continuous_const) (Nat.find_spec (thick_near h hε X))
  have b : sitescore e X (elect h hε X) ≤ topscore e X := le_ciSup (score_bound h X) _
  have c : topscore e X ≤ sitescore e X (elect h hε X) + ε := ciSup_le a
  rw [abs_le]; constructor <;> linarith

/-- Request the columns one after another and then choose. -/
def columns {β : Type*} [MeasurableSpace β] (f : (Fin n → Fin d → ℝ) → β) (hf : Measurable f) : Procedure Unit n d β where
  ask j _ := (if h : j < d then Pi.single ⟨j, h⟩ 1 else 0, 0)
  out s := f fun l j => (s.2 j).1 l
  ask_meas _ := measurable_const
  out_meas := hf.comp (by fun_prop)
  one _ _ := Or.inr rfl

theorem columns_replies {β : Type*} [MeasurableSpace β] (f : (Fin n → Fin d → ℝ) → β) (hf : Measurable f) (X : Matrix (Fin n) (Fin d) ℝ) (T : ℕ) (j : Fin d) (hj : (j : ℕ) < T) :
    ((columns f hf).replies () X T j).1 = X.col j := by
  induction T with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ T ih =>
    rw [Procedure.replies]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with a | a
    · rw [Function.update_of_ne a.ne]; exact ih a
    · rw [a, Function.update_self]
      have : T < d := a ▸ j.2
      simp only [columns, this, dif_pos]
      rw [Matrix.mulVec_single_one]
      congr 1; exact Fin.ext a.symm

theorem columns_result {β : Type*} [MeasurableSpace β] (f : (Fin n → Fin d → ℝ) → β) (hf : Measurable f) {T : ℕ} (hT : d ≤ T) (X : Fin n → Fin d → ℝ) : (columns f hf).result T () X = f X := by
  change f _ = f X
  congr 1
  funext l j
  exact congrFun (columns_replies f hf X T j (j.2.trans_le hT)) l

/-- **As many products as coordinates suffice**, for every number of centers. -/
theorem columns_attain (h : Simplex r e) {n d T : ℕ → ℕ} (hT : ∀ᶠ k in atTop, d k ≤ T k) :
    ∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (ρ : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (ρ k)) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Attains e ρ n d T P := by
  have p (k : ℕ) : (0:ℝ) < 1 / ((k:ℝ) + 1) := Nat.one_div_pos_of_nat
  refine ⟨fun _ => Unit, fun _ => inferInstance, fun _ => Measure.dirac (), fun _ => inferInstance, fun k => columns (elect h (p k)) (elect_meas h (p k)), fun ε hε => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hT, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with k hk small
  refine (measure_mono_null (t := ∅) ?_ measure_empty).symm
  rintro ⟨_, X⟩ q
  exfalso
  have q' : ε ≤ |topscore e X - sitescore e X ((columns (elect h (p k)) (elect_meas h (p k))).result (T k) () X)| := q
  rw [columns_result _ _ hk] at q'
  linarith [elect_near h (p k) X]
end GaussianCenters
#print axioms GaussianCenters.columns_attain
