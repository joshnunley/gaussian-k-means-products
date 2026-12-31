import FiveOracle
/-! **Procedures which look at the rows.** A plan chooses the next combination of rows from a seed and the images of the
directions found so far. Each step needs one backward and one forward product. -/
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Matrix
noncomputable section
namespace GaussianCenters
open Access.Exposure (State noise fill nrm ansL measurable_nrm measurable_mvec measurable_mtrans measurable_msub measurable_mmul)
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Left directions, right directions and their images. -/
abbrev Past (n d : ℕ) := (ℕ → Fin n → ℝ) × (ℕ → Fin d → ℝ) × (ℕ → Fin n → ℝ)

/-- The span of the first directions. -/
def span {ι : Type*} [Fintype ι] (B : ℕ → ι → ℝ) (k : ℕ) : Matrix ι ι ℝ := ∑ i ∈ Finset.range k, vecMulVec (B i) (B i)

/-- Keep the first entries. -/
def keep {E : Type*} [Zero E] (i : ℕ) (f : ℕ → E) (k : ℕ) : E := if k < i then f k else 0

theorem keep_succ {E : Type*} [Zero E] (i : ℕ) (f : ℕ → E) : Function.update (keep i f) i (f i) = keep (i + 1) f := by
  funext k
  by_cases h : k = i
  · subst h; simp [keep]
  · rw [Function.update_of_ne h]
    unfold keep
    split_ifs <;> first | rfl | omega

theorem span_keep {ι : Type*} [Fintype ι] (B : ℕ → ι → ℝ) (k : ℕ) : span (keep k B) k = span B k :=
  Finset.sum_congr rfl fun i hi => by simp [keep, Finset.mem_range.mp hi]

theorem span_meas {α ι : Type*} [MeasurableSpace α] [Fintype ι] {B : α → ℕ → ι → ℝ} (hB : Measurable B) (k : ℕ) : Measurable fun x => span (B x) k := by
  unfold span
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  simp only [Matrix.sum_apply, vecMulVec_apply]
  refine Finset.measurable_sum _ fun i _ => ?_
  have m (c) : Measurable fun x => B x i c := (measurable_pi_apply c).comp ((measurable_pi_apply i).comp hB)
  exact (m a).mul (m b)

/-- A plan for the backward requests. -/
structure Plan (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  req : ℕ → Ω × (ℕ → Fin n → ℝ) → Fin n → ℝ
  meas : ∀ j, Measurable (req j)

namespace Plan
variable (g : Plan Ω n)

/-- The new left direction. -/
def next (j : ℕ) (ω : Ω) (s : Past n d) : Fin n → ℝ := nrm ((1 - span s.1 j) *ᵥ g.req j (ω, s.2.2))

/-- One step, given the answers. -/
def step (j : ℕ) (ω : Ω) (s : Past n d) (z : Fin d → ℝ) (a : Fin n → ℝ) : Past n d :=
  (Function.update s.1 j (g.next j ω s), Function.update s.2.1 j (nrm ((1 - span s.2.1 j) *ᵥ z)), Function.update s.2.2 j a)

/-- What is known after some steps on a given matrix. -/
def past (ω : Ω) (M : Matrix (Fin n) (Fin d) ℝ) : ℕ → Past n d
  | 0 => (0, 0, 0)
  | j + 1 => g.step j ω (past ω M j) (Mᵀ *ᵥ g.next j ω (past ω M j)) (M *ᵥ nrm ((1 - span (past ω M j).2.1 j) *ᵥ (Mᵀ *ᵥ g.next j ω (past ω M j))))

theorem next_meas (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω} {s : α → Past n d} (ha : Measurable a) (hs : Measurable s) : Measurable fun x => g.next j (a x) (s x) :=
  measurable_nrm.comp (measurable_mvec (measurable_msub measurable_const (span_meas hs.fst j)) ((g.meas j).comp (ha.prodMk hs.snd.snd)))

theorem update_meas {α E : Type*} [MeasurableSpace α] [MeasurableSpace E] {f : α → ℕ → E} {b : α → E} (hf : Measurable f) (hb : Measurable b) (j : ℕ) : Measurable fun x => Function.update (f x) j (b x) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = j
  · subst h; simpa using hb
  · simp only [Function.update_of_ne h]
    exact (measurable_pi_apply i).comp hf

theorem dir_meas (j : ℕ) {α : Type*} [MeasurableSpace α] {s : α → Past n d} {z : α → Fin d → ℝ} (hs : Measurable s) (hz : Measurable z) : Measurable fun x => nrm ((1 - span (s x).2.1 j) *ᵥ z x) :=
  measurable_nrm.comp (measurable_mvec (measurable_msub measurable_const (span_meas hs.snd.fst j)) hz)

theorem step_meas (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω} {s : α → Past n d} {z : α → Fin d → ℝ} {b : α → Fin n → ℝ} (ha : Measurable a) (hs : Measurable s) (hz : Measurable z) (hb : Measurable b) :
    Measurable fun x => g.step j (a x) (s x) (z x) (b x) :=
  (update_meas hs.fst (g.next_meas j ha hs) j).prodMk ((update_meas hs.snd.fst (dir_meas j hs hz) j).prodMk (update_meas hs.snd.snd hb j))

theorem past_meas (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω} {M : α → Matrix (Fin n) (Fin d) ℝ} (ha : Measurable a) (hM : Measurable M) : Measurable fun x => g.past (a x) (M x) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have z := measurable_mvec (measurable_mtrans hM) (g.next_meas j ha ih)
    exact g.step_meas j ha ih z (measurable_mvec hM (dir_meas j ih z))

/-- The backward requests for the exposure. -/
def query (d : ℕ) (ω : Ω) (j : ℕ) : Expose.Query (Fin n) (Fin d) where
  y s := g.req j (ω, (g.past ω s.2.2 j).2.2)
  x _ := 0
  my := (g.meas j).comp (measurable_const.prodMk (g.past_meas j measurable_const measurable_snd.snd).snd.snd)
  mx := measurable_const
  one _ := Or.inr rfl

variable (ω : Ω) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

/-- On a completed matrix the procedure finds the directions of the exposure. -/
theorem past_fill (i : ℕ) : ∀ N, i ≤ N → ∀ X, g.past ω (fill (Expose.sim (g.query d ω) ξ N) X) i =
    (keep i (Expose.lft (g.query d ω) ξ), keep i (Expose.rgt (g.query d ω) ξ), keep i (Expose.img (g.query d ω) ξ)) := by
  set q := g.query d ω with hq
  induction i with
  | zero => intro N _ X; rfl
  | succ i ih =>
    intro N hN X
    have h1 := ih N (by omega) X
    have h2 := ih i le_rfl 0
    have h0 : fill (Expose.sim q ξ i) 0 = (Expose.sim q ξ i).2.2 := by simp [fill]
    rw [h0] at h2
    have L : g.next i ω (g.past ω (fill (Expose.sim q ξ N) X) i) = Expose.lft q ξ i := by
      rw [h1]
      unfold next
      change nrm ((1 - span (keep i (Expose.lft q ξ)) i) *ᵥ g.req i (ω, keep i (Expose.img q ξ))) = nrm ((1 - (Expose.sim q ξ i).1) *ᵥ g.req i (ω, (g.past ω (Expose.sim q ξ i).2.2 i).2.2))
      rw [h2, span_keep, Expose.sim_A]; rfl
    have Z := Expose.fill_left q ξ (show i < N by omega) X
    have V : nrm ((1 - span (g.past ω (fill (Expose.sim q ξ N) X) i).2.1 i) *ᵥ ((fill (Expose.sim q ξ N) X)ᵀ *ᵥ Expose.lft q ξ i)) = Expose.rgt q ξ i := by
      rw [h1, Z]
      change nrm ((1 - span (keep i (Expose.rgt q ξ)) i) *ᵥ _) = nrm ((1 - (Expose.sim q ξ i).2.1) *ᵥ (ansL (Expose.sim q ξ i) (Expose.lft q ξ i) (ξ i).1 + 0))
      rw [span_keep, Expose.sim_C, add_zero]; rfl
    rw [past, L, V, Expose.fill_right q ξ (show i < N by omega)]
    unfold step
    rw [L, V, h1]
    simp only [keep_succ]

/-- What is known, computed from the replies. -/
def recall (ω : Ω) (R : Replies n d) : ℕ → Past n d
  | 0 => (0, 0, 0)
  | j + 1 => g.step j ω (recall ω R j) (R (2 * j)).2 (R (2 * j + 1)).1

theorem recall_meas (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω} {R : α → Replies n d} (ha : Measurable a) (hR : Measurable R) : Measurable fun x => g.recall (a x) (R x) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih => exact g.step_meas j ha ih ((measurable_pi_apply _).comp hR).snd ((measurable_pi_apply _).comp hR).fst

theorem recall_congr {R R' : Replies n d} (j : ℕ) (h : ∀ k < 2 * j, R k = R' k) : g.recall ω R j = g.recall ω R' j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [recall, recall, ih fun k hk => h k (by omega), h (2 * j) (by omega), h (2 * j + 1) (by omega)]

variable {β : Type*} [MeasurableSpace β]

/-- The procedure which follows the plan for `p` steps. -/
def follow (p : ℕ) (o : Ω × Past n d → β) (ho : Measurable o) : Procedure Ω n d β where
  ask j s := if j % 2 = 0 then (0, g.next (j / 2) s.1 (g.recall s.1 s.2 (j / 2))) else (nrm ((1 - span (g.recall s.1 s.2 (j / 2)).2.1 (j / 2)) *ᵥ (s.2 (2 * (j / 2))).2), 0)
  out s := o (s.1, g.recall s.1 s.2 p)
  ask_meas j := by
    have r := g.recall_meas (j / 2) (measurable_fst (α := Ω) (β := Replies n d)) measurable_snd
    split_ifs
    · exact measurable_const.prodMk (g.next_meas _ measurable_fst r)
    · exact (dir_meas _ r ((measurable_pi_apply _).comp measurable_snd).snd).prodMk measurable_const
  out_meas := ho.comp (measurable_fst.prodMk (g.recall_meas p measurable_fst measurable_snd))
  one j s := by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem reply_keep (P : Procedure Ω n d β) (M : Matrix (Fin n) (Fin d) ℝ) {k j : ℕ} (h : k < j) : P.replies ω M j k = P.replies ω M (k + 1) k := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with a | a
    · rw [Procedure.replies, Function.update_of_ne a.ne, ih a]
    · rw [a]

theorem recall_past (p : ℕ) (o : Ω × Past n d → β) (ho : Measurable o) (M : Matrix (Fin n) (Fin d) ℝ) (i : ℕ) : g.recall ω ((g.follow p o ho).replies ω M (2 * i)) i = g.past ω M i := by
  set P := g.follow (d := d) p o ho with hP
  induction i with
  | zero => rfl
  | succ i ih =>
    have c1 : g.recall ω (P.replies ω M (2 * (i + 1))) i = g.past ω M i := by
      rw [← ih]
      exact g.recall_congr ω i fun k hk => by rw [reply_keep ω P M (show k < 2 * (i + 1) by omega), reply_keep ω P M hk]
    have c2 : g.recall ω (P.replies ω M (2 * i + 1)) i = g.past ω M i := by
      rw [← ih]
      exact g.recall_congr ω i fun k hk => by rw [reply_keep ω P M (show k < 2 * i + 1 by omega), reply_keep ω P M hk]
    have a1 : P.ask (2 * i) (ω, P.replies ω M (2 * i)) = (0, g.next i ω (g.past ω M i)) := by
      simp [hP, follow, ← ih]
    have r1 : P.replies ω M (2 * i + 1) (2 * i) = (0, Mᵀ *ᵥ g.next i ω (g.past ω M i)) := by
      rw [Procedure.replies, Function.update_self, a1]; simp
    have a2 : P.ask (2 * i + 1) (ω, P.replies ω M (2 * i + 1)) = (nrm ((1 - span (g.past ω M i).2.1 i) *ᵥ (Mᵀ *ᵥ g.next i ω (g.past ω M i))), 0) := by
      have o1 : (2 * i + 1) % 2 = 1 := by omega
      have o2 : (2 * i + 1) / 2 = i := by omega
      have : P.ask (2 * i + 1) (ω, P.replies ω M (2 * i + 1)) = (nrm ((1 - span (g.recall ω (P.replies ω M (2 * i + 1)) i).2.1 i) *ᵥ (P.replies ω M (2 * i + 1) (2 * i)).2), 0) := by
        simp only [hP, follow, o1, o2]; rfl
      rw [this, c2, r1]
    have r2 : (P.replies ω M (2 * (i + 1)) (2 * i + 1)).1 = M *ᵥ nrm ((1 - span (g.past ω M i).2.1 i) *ᵥ (Mᵀ *ᵥ g.next i ω (g.past ω M i))) := by
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Procedure.replies, Function.update_self, a2]
    rw [recall, c1, reply_keep ω P M (show 2 * i < 2 * (i + 1) by omega), r1, r2, past]

/-- The output is computed from what is known after `p` steps. -/
theorem follow_result (p : ℕ) (o : Ω × Past n d → β) (ho : Measurable o) (M : Matrix (Fin n) (Fin d) ℝ) : (g.follow p o ho).result (2 * p) ω M = o (ω, g.past ω M p) := by
  unfold Procedure.result
  change o (ω, g.recall ω _ p) = _
  rw [g.recall_past ω p o ho M p]
end Plan
end GaussianCenters
#print axioms GaussianCenters.Plan.follow_result
#print axioms GaussianCenters.Plan.past_fill
