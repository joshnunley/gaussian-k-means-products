import FiveLag
import FivePair
import FiveCrown
/-! **Lemma 6 for algorithms**: with few products the score stays below the limit of the best score by a fixed amount. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (St fr)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

theorem frame_matrix_meas {d : ℕ} : Measurable (fr : St d (Fin r) → Matrix (Fin d) (Fin r) ℝ) := measurable_subtype_coe

/-- **The second assertion of Theorem 1 under the condition of Lemma 6.** There are `δ, η > 0` such that no family of procedures with at most
`δ d` products reaches the limit of the best score up to `η` with a probability bounded away from zero. -/
def Costly (e : Fin (r + 1) → Ev r) : Prop := ∃ δ > (0:ℝ), ∃ η > (0:ℝ), ∀ {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ}
  (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → (∀ᶠ k in atTop, (T k : ℝ) ≤ δ * d k) →
  Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | crown e - η ≤ sitescore e p.2 ((P k).result (T k) p.1 p.2)}) atTop (𝓝 0)

/-- One dimension: the returned sites, their nearest frame and the list of the frame. -/
theorem gap_step (h : Simplex r e) {Ω : Type*} [MeasurableSpace Ω] {n d T : ℕ} (P : Procedure Ω n d (Fin (r + 1) → Ev d)) {q : (Fin (r + 1) → Ev d) → St d (Fin r)} (mq : Measurable q)
    (hq : ∀ A, Nearest e A (q A)) {ε₀ η s ε : ℝ} (hη : 0 < η) (hs : s ≤ η / 4) (hε : ε ≤ ε₀) (below : ∀ v z : ℕ → Ev r, Feasible e (T + r) (ε₀ • 1) v z → tale (T + r) v z ≤ crown e - η)
    (p : Ω × Matrix (Fin n) (Fin d) ℝ) (hp : crown e - η / 4 ≤ sitescore e p.2 (P.result T p.1 p.2)) :
    ¬(P.post (fun A => fr (q A)) (frame_matrix_meas.comp mq)).Sound T e s ε p ∨ (∃ A u, Nearest e A u ∧ -η ≤ sitescore e p.2 A ∧ framescore e p.2 u + η / 4 < sitescore e p.2 A) := by
  by_contra c
  rw [not_or, not_not] at c
  obtain ⟨c1, c2⟩ := c
  have c3 := Procedure.Sound.mono _ T hs hε c1
  have v := below _ _ c3.2
  have v' := (abs_le.mp c3.1).2
  have fv : (P.post (fun A => fr (q A)) (frame_matrix_meas.comp mq)).frameval T e p = framescore e p.2 (q (P.result T p.1 p.2)) := by
    simp only [Procedure.frameval, Procedure.image, Procedure.post_result, framescore]
  rw [fv] at v'
  have M0 := crown_nonneg h
  exact c2 ⟨_, _, hq (P.result T p.1 p.2), by linarith, by linarith⟩

/-- **A gap between the values of lists and the limit gives a gap for procedures**, for lengths with a given property. -/
theorem gap_run (h : Simplex r e) {ε₀ η : ℝ} (he : 0 < ε₀) (hη : 0 < η) {S : ℕ → Prop} (below : ∀ p, S p → ∀ v z : ℕ → Ev r, Feasible e p (ε₀ • 1) v z → tale p v z ≤ crown e - η) :
    ∃ δ > (0:ℝ), ∀ {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ}
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → (∀ᶠ k in atTop, (T k : ℝ) ≤ δ * d k) → (∀ᶠ k in atTop, S (T k + r)) →
    Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | crown e - η / 4 ≤ sitescore e p.2 ((P k).result (T k) p.1 p.2)}) atTop (𝓝 0) := by
  have s0 := slope_pos h
  set δ := min 1 ((η / 4 / slope e) ^ 2) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have δ1 : slope e * √δ ≤ η / 4 := by
    have : √δ ≤ η / 4 / slope e := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
    calc _ ≤ slope e * (η / 4 / slope e) := mul_le_mul_of_nonneg_left this s0.le
      _ = η / 4 := by field_simp
  refine ⟨δ / 4, by positivity, fun {Ω} _ ρ _ {n d T} P hd hn hT hS => ?_⟩
  obtain ⟨k₀, hk₀'⟩ := ((hd.eventually_ge_atTop r).and hS).exists_forall_of_atTop
  have hk₀ (k) (hk : k₀ ≤ k) := (hk₀' k hk).1
  rw [← tendsto_add_atTop_iff_nat k₀]
  have sh := tendsto_add_atTop_nat k₀
  have hd' := hd.comp sh
  have hn' := hn.comp sh
  have hT' := sh.eventually hT
  choose q mq hq using fun k => exists_nearest (hk₀ (k + k₀) (Nat.le_add_left _ _)) (mean (top e)) e
  have T1 : ∀ᶠ k in atTop, (T (k + k₀) + r : ℝ) ≤ δ / 2 * d (k + k₀) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hd'
    filter_upwards [this.eventually_ge_atTop (r / (δ / 4)), hT'] with k hk hk'
    simp only [Function.comp] at hk
    rw [div_le_iff₀ (by positivity)] at hk
    linarith
  have l1 := sound_limit h (fun k => ρ (k + k₀)) (fun k => (P (k + k₀)).post (fun A => fr (q k A)) (frame_matrix_meas.comp (mq k))) (n := fun k => n (k + k₀)) (d := fun k => d (k + k₀)) (T := fun k => T (k + k₀))
    (fun k ω X => by rw [Procedure.post_result]; exact (q k _).2) hd' hn' δ0 ((min_le_left _ _).trans (by norm_num)) (lt_min he one_pos) (min_le_right ε₀ 1) T1
  have l2 := localize h hd' hn' η (show 0 < η / 4 by positivity)
  have l3 := (ENNReal.tendsto_toReal_zero_iff (fun k => measure_ne_top _ _)).mp l2
  have l4 := l1.add l3
  rw [add_zero] at l4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l4 (fun _ => zero_le) fun k => ?_
  refine (measure_mono (t := {p | ¬((P (k + k₀)).post (fun A => fr (q k A)) (frame_matrix_meas.comp (mq k))).Sound (T (k + k₀)) e (slope e * √δ) (min ε₀ 1) p} ∪
    (univ : Set (Ω (k + k₀))) ×ˢ {X : Fin (n (k + k₀)) → Fin (d (k + k₀)) → ℝ | ∃ A u, Nearest e A u ∧ -η ≤ sitescore e X A ∧ framescore e X u + η / 4 < sitescore e X A}) fun p hp => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  · rcases gap_step h (P (k + k₀)) (mq k) (fun A => hq k A) hη δ1 (min_le_left _ _) (below _ (hk₀' (k + k₀) (Nat.le_add_left _ _)).2) p hp with a | a
    · exact Or.inl a
    · exact Or.inr ⟨mem_univ _, a⟩
  · refine (Measure.prod_prod _ _).trans_le ?_
    rw [measure_univ, one_mul]; exact le_rfl

theorem gap_costly (h : Simplex r e) (low : Lowstart e) : Costly e := by
  obtain ⟨ε₀, he, η, hη, below⟩ := lists_below h low
  obtain ⟨δ, hδ, run⟩ := gap_run h he hη (S := fun _ => True) fun p _ => below p
  exact ⟨δ, hδ, η / 4, by positivity, fun {Ω} _ ρ _ {n d T} P hd hn hT => run ρ P hd hn hT (Eventually.of_forall fun _ => trivial)⟩
end GaussianCenters
#print axioms GaussianCenters.gap_costly
