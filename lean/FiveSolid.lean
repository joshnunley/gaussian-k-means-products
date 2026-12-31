import FiveOdds
/-! **Feasibility is a measurable property of a list.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r p : ℕ} {e : Fin (r + 1) → Ev r} {α : Type*} [MeasurableSpace α]

/-- Coordinates with a natural index. -/
def pick (g : Fin p → ℝ) (k : ℕ) : ℝ := if h : k < p then g ⟨k, h⟩ else 0

/-- The conditional mean of the winner from the first rows of a frame. -/
def glance (e : Fin (r + 1) → Ev r) (p j : ℕ) (v : ℕ → Ev r) (g : Fin p → ℝ) : Ev r :=
  ∫ g', win e (∑ k ∈ Finset.range j, pick g k • v k + ∑ k ∈ Finset.Ico j p, pick g' k • v k) ∂gauss (Fin p)

/-- The matrix `C` at a partial Gram matrix. -/
def outlook (e : Fin (r + 1) → Ev r) (p j : ℕ) (v : ℕ → Ev r) : Mt r := fun a b => ∫ g, glance e p j v g a * glance e p j v g b ∂gauss (Fin p)

theorem mix_meas {v : α → ℕ → Ev r} (hv : ∀ k, Measurable fun x => v x k) (K : Finset ℕ) {g : α → Fin p → ℝ} (hg : Measurable g) : Measurable fun x => ∑ k ∈ K, pick (g x) k • v x k := by
  refine Finset.measurable_sum _ fun k _ => Measurable.smul (f := fun x => pick (g x) k) ?_ (hv k)
  unfold pick
  split_ifs
  · exact (measurable_pi_apply _).comp hg
  · exact measurable_const

theorem glance_meas {v : α → ℕ → Ev r} (hv : ∀ k, Measurable fun x => v x k) (j : ℕ) : Measurable fun q : α × (Fin p → ℝ) => glance e p j (v q.1) q.2 := by
  have : StronglyMeasurable (Function.uncurry fun (q : α × (Fin p → ℝ)) (g' : Fin p → ℝ) => win e (∑ k ∈ Finset.range j, pick q.2 k • v q.1 k + ∑ k ∈ Finset.Ico j p, pick g' k • v q.1 k)) := by
    refine (win_meas.comp (Measurable.add ?_ ?_)).stronglyMeasurable
    · exact mix_meas (v := fun q : (α × (Fin p → ℝ)) × (Fin p → ℝ) => v q.1.1) (fun k => (hv k).comp measurable_fst.fst) _ (g := fun q => q.1.2) measurable_fst.snd
    · exact mix_meas (v := fun q : (α × (Fin p → ℝ)) × (Fin p → ℝ) => v q.1.1) (fun k => (hv k).comp measurable_fst.fst) _ (g := fun q => q.2) measurable_snd
  exact this.integral_prod_right.measurable

theorem outlook_meas {v : α → ℕ → Ev r} (hv : ∀ k, Measurable fun x => v x k) (j : ℕ) (a b : Fin r) : Measurable fun x => outlook e p j (v x) a b := by
  have c (a : Fin r) : Measurable fun q : α × (Fin p → ℝ) => glance e p j (v q.1) q.2 a := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp (glance_meas hv j)
  exact ((c a).mul (c b)).stronglyMeasurable.integral_prod_right.measurable

theorem posSemidef_closed : IsClosed {M : Mt r | M.PosSemidef} := by
  have e : {M : Mt r | M.PosSemidef} = {M | Mᴴ = M} ∩ ⋂ x : Fin r → ℝ, {M | 0 ≤ star x ⬝ᵥ M *ᵥ x} := by
    ext M
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.1, h.dotProduct_mulVec_nonneg⟩, fun h => PosSemidef.of_dotProduct_mulVec_nonneg h.1 h.2⟩
  rw [e]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => isClosed_le continuous_const ?_)
  unfold mulVec dotProduct
  fun_prop

theorem gram_meas {v : α → ℕ → Ev r} (hv : ∀ k, Measurable fun x => v x k) (K : Finset ℕ) (a b : Fin r) : Measurable fun x => gram (v x) K a b := by
  have c (k) (a : Fin r) : Measurable fun x => v x k a := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp (hv k)
  have : (fun x => gram (v x) K a b) = fun x => ∑ k ∈ K, v x k a * v x k b := by
    funext x; unfold gram; rw [Matrix.sum_apply]; rfl
  rw [this]
  exact Finset.measurable_sum _ fun k _ => (c k a).mul (c k b)

theorem pick_law (v : ℕ → Ev r) {K : Finset ℕ} (hK : K ⊆ Finset.range p) : (gauss (Fin p)).map (fun g => ∑ k ∈ K, pick g k • v k) = gau (gram v K) := row_law v K hK

theorem pick_meas (v : ℕ → Ev r) (K : Finset ℕ) : Measurable fun g : Fin p → ℝ => ∑ k ∈ K, pick g k • v k := mix_meas (v := fun _ => v) (fun _ => measurable_const) K measurable_id

theorem glance_look {v : ℕ → Ev r} (hv : gram v (Finset.range p) = 1) {j : ℕ} (hj : j ≤ p) (g : Fin p → ℝ) : glance e p j v g = look e (gram v (Finset.range j)) (∑ k ∈ Finset.range j, pick g k • v k) := by
  unfold glance look
  have := integral_map (μ := gauss (Fin p)) (pick_meas v (Finset.Ico j p)).aemeasurable (f := fun y => win e (∑ k ∈ Finset.range j, pick g k • v k + y)) (win_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  rw [pick_law v (p := p) (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2), gram_split v hj hv] at this
  exact this.symm

theorem outlook_eq {v : ℕ → Ev r} (hv : gram v (Finset.range p) = 1) {j : ℕ} (hj : j ≤ p) : outlook e p j v = forecast e (gram v (Finset.range j)) := by
  have g1 := glance_look (e := e) hv hj
  funext a b
  have c (a : Fin r) : Measurable fun x => look e (gram v (Finset.range j)) x a := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp look_meas
  have := integral_map (μ := gauss (Fin p)) (pick_meas v (Finset.range j)).aemeasurable (f := fun y => look e (gram v (Finset.range j)) y a * look e (gram v (Finset.range j)) y b) ((c a).mul (c b)).aestronglyMeasurable
  rw [pick_law v (p := p) (Finset.range_subset_range.mpr hj)] at this
  unfold outlook forecast
  simp only [g1]
  exact this.symm

theorem feasible_meas {L : Mt r} {v z : α → ℕ → Ev r} (hv : ∀ k, Measurable fun x => v x k) (hz : ∀ k, Measurable fun x => z x k) : MeasurableSet {x | Feasible e p L (v x) (z x)} := by
  have m {f : α → Mt r} (h : ∀ a b, Measurable fun x => f x a b) : Measurable f := measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr (h a)
  have o : OpensMeasurableSpace (Mt r) := inferInstanceAs (OpensMeasurableSpace (Fin r → Fin r → ℝ))
  have e1 : {x | Feasible e p L (v x) (z x)} = {x | gram (v x) (Finset.range p) = 1} ∩ ⋂ j ∈ Finset.range p, {x | (outlook e p j (v x) + L - gram (z x) (Finset.range (j + 1))).PosSemidef} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · refine fun h => ⟨h.frame, fun j hj => ?_⟩
      rw [outlook_eq h.frame (Finset.mem_range.mp hj).le]; exact le_iff.mp (h.predict j (Finset.mem_range.mp hj))
    · refine fun h => ⟨h.1, fun j hj => ?_⟩
      rw [← outlook_eq h.1 hj.le]; exact le_iff.mpr (h.2 j (Finset.mem_range.mpr hj))
  rw [e1]
  refine (m (gram_meas hv _) (isClosed_singleton (x := (1 : Mt r))).measurableSet).inter (Finset.measurableSet_biInter _ fun j _ => ?_)
  refine (m fun a b => ?_) posSemidef_closed.measurableSet
  exact ((outlook_meas hv j a b).add_const _).sub (gram_meas hz _ a b)
end GaussianCenters
