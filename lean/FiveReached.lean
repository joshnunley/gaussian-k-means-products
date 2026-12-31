import FiveBlock
/-! **Attainment.** A slowly growing number of products attains the best score when `h^{-1/2}` is concave. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- **Attainment**: the score after the allowed number of products agrees with the best score up to a quantity that tends to zero in probability. -/
def Attains (e : Fin (r + 1) → Ev r) {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) (n d T : ℕ → ℕ) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | ε ≤ |topscore e p.2 - sitescore e p.2 ((P k).result (T k) p.1 p.2)|}) atTop (𝓝 0)

namespace Procedure
variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {n d : ℕ}

/-- The first replies. -/
def early (N : ℕ) (s : Replies n d) : Replies n d := fun j => if j < N then s j else 0

theorem early_meas (N : ℕ) : Measurable (early (n := n) (d := d) N) := by
  refine measurable_pi_lambda _ fun j => ?_
  unfold early
  split_ifs
  · exact measurable_pi_apply j
  · exact measurable_const

/-- Stop after `N` products. -/
def halt (P : Procedure Ω n d β) (N : ℕ) : Procedure Ω n d β where
  ask j s := if j < N then P.ask j s else 0
  out s := P.out s
  ask_meas j := by split_ifs; exacts [P.ask_meas j, measurable_const]
  out_meas := P.out_meas
  one j s := by split_ifs; exacts [P.one j s, Or.inl rfl]

theorem replies_late (P : Procedure Ω n d β) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : ∀ N j, N ≤ j → P.replies ω X N j = 0
  | 0, _, _ => rfl
  | N + 1, j, h => by rw [replies, Function.update_of_ne (by omega), replies_late P ω X N j (by omega)]

theorem halt_replies (P : Procedure Ω n d β) (N : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (T : ℕ) : (P.halt N).replies ω X T = P.replies ω X (min T N) := by
  induction T with
  | zero => simp [replies]
  | succ T ih =>
    rw [replies, ih]
    rcases Nat.lt_or_ge T N with k | k
    · rw [min_eq_left k.le, min_eq_left (show T + 1 ≤ N from k), replies]
      simp only [halt, if_pos k]
    · rw [min_eq_right k, min_eq_right (k.trans (Nat.le_succ T))]
      simp only [halt, if_neg (not_lt.mpr k), Prod.fst_zero, Prod.snd_zero, mulVec_zero]
      exact Function.update_eq_self_iff.mpr (P.replies_late ω X N T k).symm

theorem halt_result (P : Procedure Ω n d β) {N T : ℕ} (h : N ≤ T) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : (P.halt N).result T ω X = P.result N ω X := by
  rw [result, halt_replies, min_eq_right h]; rfl
end Procedure

/-- The sites of a matrix. -/
def placed (a : ℝ) (e : Fin (r + 1) → Ev r) {d : ℕ} (Q : Matrix (Fin d) (Fin r) ℝ) (j : Fin (r + 1)) : Ev d := toLp 2 (a • (Q *ᵥ (e j).ofLp))

theorem placed_meas (a : ℝ) (e : Fin (r + 1) → Ev r) (d : ℕ) : Measurable (placed a e (d := d)) := by
  refine measurable_pi_lambda _ fun j => (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _ fun i => ?_)
  simp only [Pi.smul_apply, mulVec, dotProduct, smul_eq_mul]
  exact (Finset.measurable_sum _ fun l _ => ((measurable_pi_apply l).comp (measurable_pi_apply i)).mul_const _).const_mul _

theorem Seeds.unmark {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {w : Y → Ev r} {N : Y → ℕ → ℝ} {L : Mt r} {B : ℝ} (hw : Seeds ν w N L B) : Seeds ν (fun _ => (0 : Ev r)) N 0 0 where
  mw := measurable_const
  mN := hw.mN
  bw _ := by simp
  sN := hw.sN
  cen _ := by simp
  cov _ _ := by simp
  flip j := by obtain ⟨τ, a, -, b⟩ := hw.flip j; exact ⟨τ, a, fun _ => rfl, b⟩

theorem diagonal {Q : ℕ → ℕ → Prop} (h : ∀ m, ∀ᶠ k in atTop, Q m k) : ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᶠ k in atTop, Q (φ k) k := by
  choose K hK using fun m => eventually_atTop.mp (h m)
  refine ⟨fun k => Nat.findGreatest (fun m => K m ≤ k) k, tendsto_atTop.mpr fun M => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (max M (K M))] with k hk
    exact Nat.le_findGreatest ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  · filter_upwards [eventually_ge_atTop (K 0)] with k hk
    exact hK _ k (Nat.findGreatest_spec (P := fun m => K m ≤ k) (Nat.zero_le k) hk)

/-- **A fixed list** is realized by procedures for sites. -/
theorem list_sites (h : Simplex r e) {p : ℕ} {v z : ℕ → Ev r} (f : Feasible e p 0 v z) {ε : ℝ} (hε : 0 < ε) : ∃ P : ∀ n d, Procedure (Fin n → (ℕ → Bool) × (ℕ → Bool)) n d (Fin (r + 1) → Ev d),
    ∀ {n d : ℕ → ℕ}, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop →
      Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => tosses.prod tosses).prod (datalaw (n k) (d k))) {q | sitescore e q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) < tale p v z - ε}) atTop (𝓝 0) := by
  obtain ⟨w, β, hw⟩ := seeds_exist (r := r) PosSemidef.zero
  obtain ⟨P, hP, lim⟩ := products_attain h hw.unmark f hε
  refine ⟨fun n d => (P n d).post (placed (mean (top e)) e) (placed_meas _ e d), fun {n d} hd hn => ?_⟩
  have evn : ∀ᶠ k in atTop, 0 < n k := by
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    by_contra c
    rw [Nat.eq_zero_of_not_pos c] at hk
    simp at hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (lim hd hn) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [evn, hd.eventually_gt_atTop 0, hd.eventually_ge_atTop r] with k n0 d0 rd
  refine measure_mono fun q hq => ?_
  let u : St (d k) (Fin r) := ⟨(P (n k) (d k)).result (2 * p) q.1 q.2, hP _ _ rd _ _⟩
  have a : sitescore e q.2 (((P (n k) (d k)).post (placed (mean (top e)) e) (placed_meas _ e (d k))).result (2 * p) q.1 q.2) = scored e (fun _ => (0 : Ev r)) q.1 q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) := by
    refine (congrArg (sitescore e q.2) (Procedure.post_result (P (n k) (d k)) (placed (mean (top e)) e) (placed_meas _ e (d k)) (2 * p) q.1 q.2)).trans ?_
    refine (score_sites h n0 d0 q.2 u).trans ?_
    simp only [framescore, scored, inner_zero_left, add_zero]; rfl
  have b : sitescore e q.2 (((P (n k) (d k)).post (placed (mean (top e)) e) (placed_meas _ e (d k))).result (2 * p) q.1 q.2) < tale p v z - ε := hq
  rw [a] at b
  change ε < |_|
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem side_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A B : Set (α × β)} {C : Set β} (h : ∀ q ∈ B, q ∈ A ∨ q.2 ∈ C) : μ.prod ν B ≤ μ.prod ν A + ν C := by
  refine (measure_mono (t := A ∪ univ ×ˢ C) fun q hq => ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl ((Measure.prod_prod _ _).trans_le (by rw [measure_univ, one_mul]))))
  rcases h q hq with a | a
  · exact Or.inl a
  · exact Or.inr ⟨mem_univ _, a⟩

/-- **A diverging number of products suffices** when `h^{-1/2}` is concave. -/
theorem slow_attains (h : Simplex r e) (cv : ConcaveOn ℝ (Ico 0 1) (recipe (chi e))) {n d T : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hT : Tendsto T atTop atTop) :
    ∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (ρ : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (ρ k)) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Attains e ρ n d T P := by
  let γ : ℕ → ℝ := fun m => 1 / ((m:ℝ) + 1)
  have γ0 (m) : 0 < γ m := by positivity
  have γl : Tendsto γ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have step (m : ℕ) : ∃ (p : ℕ) (P : ∀ n d, Procedure (Fin n → (ℕ → Bool) × (ℕ → Bool)) n d (Fin (r + 1) → Ev d)),
      Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => tosses.prod tosses).prod (datalaw (n k) (d k))) {q | sitescore e q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) < crown e - 2 * γ m}) atTop (𝓝 0) := by
    obtain ⟨p, v, z, f, l⟩ := lists_reach h cv (γ0 m)
    obtain ⟨P, lim⟩ := list_sites h f (γ0 m)
    refine ⟨p, P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (lim hd hn) (fun _ => zero_le) fun k => measure_mono fun q hq => ?_⟩
    have a : sitescore e q.2 ((P (n k) (d k)).result (2 * p) q.1 q.2) < crown e - 2 * γ m := hq
    exact a.trans (by linarith)
  choose p P lim using step
  obtain ⟨φ, hφ, good⟩ := diagonal (Q := fun m k => 2 * p m ≤ T k ∧ ((Measure.pi fun _ : Fin (n k) => tosses.prod tosses).prod (datalaw (n k) (d k))) {q | sitescore e q.2 ((P m (n k) (d k)).result (2 * p m) q.1 q.2) < crown e - 2 * γ m} ≤ ENNReal.ofReal (γ m))
    fun m => (hT.eventually_ge_atTop _).and ((ENNReal.tendsto_nhds_zero.mp (lim m)) _ (ENNReal.ofReal_pos.mpr (γ0 m)))
  refine ⟨fun k => Fin (n k) → (ℕ → Bool) × (ℕ → Bool), fun k => inferInstance, fun k => Measure.pi fun _ => tosses.prod tosses, fun k => inferInstance, fun k => (P (φ k) (n k) (d k)).halt (2 * p (φ k)), fun ε hε => ?_⟩
  have γφ : Tendsto (fun k => γ (φ k)) atTop (𝓝 0) := γl.comp hφ
  have z1 : Tendsto (fun k => ENNReal.ofReal (γ (φ k))) atTop (𝓝 0) := by simpa using ENNReal.tendsto_ofReal γφ
  have z2 : Tendsto (fun k => datalaw (n k) (d k) {X | ε / 2 ≤ |topscore e X - crown e|}) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_toReal_zero_iff (fun k => measure_ne_top _ _)).mp ?_
    exact full_limit h hd hn (half_pos hε)
  have z3 := z1.add z2
  rw [add_zero] at z3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z3 (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [good, γφ.eventually_lt_const (show 0 < ε / 4 by positivity)] with k hk small
  refine (side_le (A := {q | sitescore e q.2 ((P (φ k) (n k) (d k)).result (2 * p (φ k)) q.1 q.2) < crown e - 2 * γ (φ k)}) (C := {X | ε / 2 ≤ |topscore e X - crown e|}) fun q hq => ?_).trans (add_le_add hk.2 le_rfl)
  have a : ε ≤ |topscore e q.2 - sitescore e q.2 (((P (φ k) (n k) (d k)).halt (2 * p (φ k))).result (T k) q.1 q.2)| := hq
  have eq := congrArg (sitescore e q.2) (Procedure.halt_result (P (φ k) (n k) (d k)) hk.1 q.1 q.2)
  rw [eq] at a
  set s := sitescore e q.2 ((P (φ k) (n k) (d k)).result (2 * p (φ k)) q.1 q.2) with hs
  have b : s ≤ topscore e q.2 := le_ciSup (score_bound h q.2) _
  rw [abs_of_nonneg (sub_nonneg.mpr b)] at a
  by_contra out
  rw [not_or] at out
  have o1 : ¬ s < crown e - 2 * γ (φ k) := out.1
  have o2 : ¬ ε / 2 ≤ |topscore e q.2 - crown e| := out.2
  have o3 := (abs_lt.mp (not_le.mp o2)).2
  linarith [not_lt.mp o1]

/-- A gap along a family of procedures excludes attainment. -/
theorem gap_fails (h : Simplex r e) {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ} (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k)))
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {η : ℝ} (hη : 0 < η)
    (gap : Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | crown e - η ≤ sitescore e p.2 ((P k).result (T k) p.1 p.2)}) atTop (𝓝 0)) : ¬ Attains e ρ n d T P := by
  intro at'
  have z1 := at' (η / 2) (half_pos hη)
  have z2 : Tendsto (fun k => datalaw (n k) (d k) {X | η / 2 ≤ |topscore e X - crown e|}) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun k => measure_ne_top _ _)).mp (full_limit h hd hn (half_pos hη))
  have z3 := (gap.add z1).add z2
  rw [add_zero, add_zero] at z3
  obtain ⟨k, hk⟩ := (z3.eventually_lt_const one_pos).exists
  refine absurd hk (not_lt.mpr ?_)
  rw [← measure_univ (μ := (ρ k).prod (datalaw (n k) (d k)))]
  refine (side_le (A := {p | crown e - η ≤ sitescore e p.2 ((P k).result (T k) p.1 p.2)} ∪ {p | η / 2 ≤ |topscore e p.2 - sitescore e p.2 ((P k).result (T k) p.1 p.2)|}) (C := {X | η / 2 ≤ |topscore e X - crown e|}) fun q _ => ?_).trans (add_le_add (measure_union_le _ _) le_rfl)
  by_contra out
  rw [mem_union, not_or, not_or] at out
  have o1 : ¬ crown e - η ≤ sitescore e q.2 ((P k).result (T k) q.1 q.2) := out.1.1
  have o2 : ¬ η / 2 ≤ |topscore e q.2 - sitescore e q.2 ((P k).result (T k) q.1 q.2)| := out.1.2
  have o3 : ¬ η / 2 ≤ |topscore e q.2 - crown e| := out.2
  have a := (abs_lt.mp (not_le.mp o2)).2
  have b := (abs_lt.mp (not_le.mp o3)).1
  linarith [not_le.mp o1]

/-- **A diverging number of products is necessary**, for every number of centers. -/
theorem attains_diverge (h : Simplex r e) {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ} (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k)))
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (at' : Attains e ρ n d T P) : Tendsto T atTop atTop := by
  by_contra c
  rw [tendsto_atTop] at c
  push Not at c
  obtain ⟨M, hM⟩ := c
  obtain ⟨φ, mono, hφ⟩ := extraction_of_frequently_atTop hM
  have t := mono.tendsto_atTop
  obtain ⟨η, hη, few⟩ := few_products h M
  exact gap_fails h (fun k => ρ (φ k)) (fun k => P (φ k)) (hd.comp t) (hn.comp t) hη
    (few (fun k => ρ (φ k)) (n := fun k => n (φ k)) (d := fun k => d (φ k)) (T := fun k => T (φ k)) (fun k => P (φ k)) (hd.comp t) (hn.comp t) (Eventually.of_forall fun k => (hφ k).le))
    fun ε hε => (at' ε hε).comp t

/-- **Attainment is possible if and only if the number of products diverges**, when `h^{-1/2}` is concave. -/
theorem attains_iff (h : Simplex r e) (cv : ConcaveOn ℝ (Ico 0 1) (recipe (chi e))) {n d T : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) :
    (∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (ρ : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (ρ k)) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Attains e ρ n d T P) ↔ Tendsto T atTop atTop :=
  ⟨fun ⟨_, _, ρ, _, P, a⟩ => attains_diverge h ρ P hd hn a, slow_attains h cv hd hn⟩
end GaussianCenters
#print axioms GaussianCenters.attains_iff
