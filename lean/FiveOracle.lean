import FiveAsk
/-! **Procedures that learn about the data through products.** One product returns `X v` or `Xᵀ h` for one supplied vector.
Requests, stopping and output are arbitrary measurable functions of the replies and of independent randomness. -/
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Matrix
noncomputable section
namespace GaussianCenters

/-- Replies to the products so far, zero where nothing has been requested yet. A forward product fills the first
component, a backward product the second. -/
abbrev Replies (n d : ℕ) := ℕ → (Fin n → ℝ) × (Fin d → ℝ)

/-- A procedure with a seed in `Ω` and output in `β`. Product number `j` is `X v` or `Xᵀ h`, where `(v, h) = ask j` depends on the seed
and the earlier replies, and one of the two vectors is zero. Both are zero when the procedure has stopped. -/
structure Procedure (Ω : Type*) [MeasurableSpace Ω] (n d : ℕ) (β : Type*) [MeasurableSpace β] where
  ask : ℕ → Ω × Replies n d → (Fin d → ℝ) × (Fin n → ℝ)
  out : Ω × Replies n d → β
  ask_meas : ∀ j, Measurable (ask j)
  out_meas : Measurable out
  one : ∀ j s, (ask j s).1 = 0 ∨ (ask j s).2 = 0

namespace Procedure
open Expose Access.Exposure
variable {Ω : Type*} [MeasurableSpace Ω] {n d r : ℕ} {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- Replies to the first products. -/
def replies (P : Procedure Ω n d β) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : ℕ → Replies n d
  | 0 => fun _ => 0
  | j + 1 => Function.update (replies P ω X j) j (X *ᵥ (P.ask j (ω, replies P ω X j)).1, Xᵀ *ᵥ (P.ask j (ω, replies P ω X j)).2)

/-- The output after `T` products. -/
def result (P : Procedure Ω n d β) (T : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : β := P.out (ω, P.replies ω X T)

/-- Change the output. -/
def post (P : Procedure Ω n d β) (f : β → γ) (hf : Measurable f) : Procedure Ω n d γ where
  ask := P.ask
  out := f ∘ P.out
  ask_meas := P.ask_meas
  out_meas := hf.comp P.out_meas
  one := P.one

theorem post_replies (P : Procedure Ω n d β) (f : β → γ) (hf : Measurable f) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) :
    (P.post f hf).replies ω X j = P.replies ω X j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [replies]; rw [ih]; rfl

theorem post_result (P : Procedure Ω n d β) (f : β → γ) (hf : Measurable f) (T : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) :
    (P.post f hf).result T ω X = f (P.result T ω X) := by
  unfold result; rw [post_replies]; rfl

theorem replies_meas (P : Procedure Ω n d β) (j : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω} {X : α → Matrix (Fin n) (Fin d) ℝ} (ha : Measurable a) (hX : Measurable X) :
    Measurable fun x => P.replies (a x) (X x) j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have q := (P.ask_meas j).comp (ha.prodMk ih)
    have h1 : Measurable fun x => (X x *ᵥ (P.ask j (a x, P.replies (a x) (X x) j)).1, (X x)ᵀ *ᵥ (P.ask j (a x, P.replies (a x) (X x) j)).2) :=
      (measurable_mvec hX q.fst).prodMk (measurable_mvec (measurable_mtrans hX) q.snd)
    refine measurable_pi_iff.2 fun i => ?_
    simp only [replies]
    by_cases h : i = j
    · subst h; simpa using h1
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp ih

theorem result_meas (P : Procedure Ω n d β) (T : ℕ) {α : Type*} [MeasurableSpace α] {a : α → Ω} {X : α → Matrix (Fin n) (Fin d) ℝ} (ha : Measurable a) (hX : Measurable X) :
    Measurable fun x => P.result T (a x) (X x) := P.out_meas.comp (ha.prodMk (P.replies_meas T ha hX))

variable (P : Procedure Ω n d (Matrix (Fin d) (Fin r) ℝ)) (T : ℕ) (ω : Ω)

/-- The products of the procedure, followed by the products with the columns of its output. -/
def machine (k : ℕ) : Expose.Query (Fin n) (Fin d) where
  y s := if k < T then (P.ask k (ω, P.replies ω s.2.2 k)).2 else 0
  x s := if k < T then (P.ask k (ω, P.replies ω s.2.2 k)).1 else if h : k - T < r then fun a => P.result T ω s.2.2 a ⟨k - T, h⟩ else 0
  my := by
    split_ifs
    · exact ((P.ask_meas k).comp (measurable_const.prodMk (P.replies_meas k measurable_const (measurable_snd.comp measurable_snd)))).snd
    · exact measurable_const
  mx := by
    split_ifs with h h
    · exact ((P.ask_meas k).comp (measurable_const.prodMk (P.replies_meas k measurable_const (measurable_snd.comp measurable_snd)))).fst
    · refine measurable_pi_iff.2 fun a => ?_
      exact measurable_entry (P.result_meas T measurable_const (measurable_snd.comp measurable_snd)) _ _
    · exact measurable_const
  one s := by
    split_ifs
    · exact (P.one k _).symm
    · exact Or.inl rfl
    · exact Or.inl rfl

variable (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

/-- Replies computed from any matrix agreeing with the transcript are the actual ones. -/
theorem persist (j : ℕ) (hj : j ≤ T) : ∀ k, j ≤ k → ∀ M, Fits (Expose.sim (P.machine T ω) ξ k) M →
    P.replies ω M j = P.replies ω (Expose.sim (P.machine T ω) ξ k).2.2 j := by
  set q := P.machine T ω with hq
  induction j with
  | zero => intro _ _ _ _; rfl
  | succ j ih =>
    intro k hk M hM
    have hjT : j < T := by omega
    have h1 := ih (by omega) k (by omega) M hM
    have h2 := ih (by omega) j le_rfl _ (fits_sim q ξ (show j ≤ k by omega))
    have ex : (q j).x (Expose.sim q ξ j) = (P.ask j (ω, P.replies ω (Expose.sim q ξ k).2.2 j)).1 := by
      rw [h2]; simp [hq, machine, hjT]
    have ey : (q j).y (Expose.sim q ξ j) = (P.ask j (ω, P.replies ω (Expose.sim q ξ k).2.2 j)).2 := by
      rw [h2]; simp [hq, machine, hjT]
    have r1 := asked_right q ξ (show j < k by omega)
    have l1 := asked_left q ξ (show j < k by omega)
    rw [ex] at r1
    rw [ey] at l1
    simp only [replies]
    rw [h1, hM.right r1, hM.left (valid_sim q ξ k) l1]

/-- The number of exposed directions. -/
def total : ℕ := T + r

theorem result_persist {k : ℕ} (hk : T ≤ k) {M : Matrix (Fin n) (Fin d) ℝ} (hM : Fits (Expose.sim (P.machine T ω) ξ k) M) :
    P.result T ω M = P.result T ω (Expose.sim (P.machine T ω) ξ k).2.2 := by
  unfold result; rw [P.persist T ω ξ T le_rfl k hk M hM]

/-- The returned columns lie in the known right span at the end. -/
theorem frame_known : (Expose.sim (P.machine T ω) ξ (T + r)).2.1 * P.result T ω (Expose.sim (P.machine T ω) ξ (T + r)).2.2 =
    P.result T ω (Expose.sim (P.machine T ω) ξ (T + r)).2.2 := by
  set q := P.machine T ω with hq
  ext a i
  have hi := i.2
  have h1 := asked_right q ξ (show T + i.1 < T + r by omega)
  have h2 : (q (T + i.1)).x (Expose.sim q ξ (T + i.1)) = fun a => P.result T ω (Expose.sim q ξ (T + r)).2.2 a i := by
    rw [P.result_persist T ω ξ (show T ≤ T + i.1 by omega) (fits_sim q ξ (show T + i.1 ≤ T + r by omega))]
    funext a
    simp [hq, machine]
  rw [h2] at h1
  exact congrFun h1 a

/-- On the completed matrix the procedure returns the frame found from the transcript, and
the image of that frame is known. -/
theorem result_fill (X : Matrix (Fin n) (Fin d) ℝ) :
    P.result T ω (fill (Expose.sim (P.machine T ω) ξ (T + r)) X) = P.result T ω (Expose.sim (P.machine T ω) ξ (T + r)).2.2 ∧
    fill (Expose.sim (P.machine T ω) ξ (T + r)) X * P.result T ω (fill (Expose.sim (P.machine T ω) ξ (T + r)) X) =
      (Expose.sim (P.machine T ω) ξ (T + r)).2.2 * P.result T ω (Expose.sim (P.machine T ω) ξ (T + r)).2.2 := by
  have hf := fits_fill (P.machine T ω) ξ (le_refl (T + r)) X
  have h1 := P.result_persist T ω ξ (Nat.le_add_right T r) hf
  refine ⟨h1, ?_⟩
  rw [h1]
  ext a i
  have h2 : (Expose.sim (P.machine T ω) ξ (T + r)).2.1 *ᵥ (fun a => P.result T ω (Expose.sim (P.machine T ω) ξ (T + r)).2.2 a i) = fun a => P.result T ω (Expose.sim (P.machine T ω) ξ (T + r)).2.2 a i := by
    funext b; exact congrFun (congrFun (P.frame_known T ω ξ) b) i
  exact congrFun (hf.right h2) a

end Procedure

namespace Expose
open Access.Exposure
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ))

/-- Answers to the left requests from the completed matrix. -/
theorem fill_left {k N : ℕ} (h : k < N) (X : Matrix ι κ ℝ) : (fill (sim q ξ N) X)ᵀ *ᵥ lft q ξ k = ansL (sim q ξ k) (lft q ξ k) (ξ k).1 := by
  have f := fits_fill q ξ (show k + 1 ≤ N from h) X
  set M := fill (sim q ξ N) X
  have := f.left (valid_sim q ξ (k + 1)) (A_lft q ξ (Nat.lt_succ_self k))
  have K : (sim q ξ (k + 1)).2.2 = (sim q ξ k).2.2 + vecMulVec (img q ξ k) (rgt q ξ k) := by rw [sim_K, sim_K, Finset.sum_range_succ]
  have a1 := lft_img q ξ (le_refl k)
  have a2 : (lft q ξ k ⬝ᵥ lft q ξ k) • ((1 - (sim q ξ k).2.1) *ᵥ (ξ k).1) = len q ξ k • rgt q ξ k :=
    (q k).fresh_eq (valid_sim q ξ k) (closed_sim q ξ k) (ξ k).1
  have a3 : len q ξ k * (lft q ξ k ⬝ᵥ lft q ξ k) = len q ξ k := by
    rcases lft_unit q ξ k with z | z
    · have : len q ξ k = 0 := by
        have : (q k).left (sim q ξ k) = 0 := z
        simp [len, Query.len, Query.fresh, this]
      rw [this, zero_mul]
    · rw [z, mul_one]
  change _ = (sim q ξ k).2.2ᵀ *ᵥ lft q ξ k + (lft q ξ k ⬝ᵥ lft q ξ k) • ((1 - (sim q ξ k).2.1) *ᵥ (ξ k).1)
  rw [this, K, transpose_add, transpose_vecMulVec, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, a2, dotProduct_comm, a1, a3, mul_comm, mul_smul, (rgt_unit q ξ k).smul_self]

theorem fill_right {k N : ℕ} (h : k < N) (X : Matrix ι κ ℝ) : fill (sim q ξ N) X *ᵥ rgt q ξ k = img q ξ k := by
  rw [(fits_fill q ξ (show k + 1 ≤ N from h) X).right (C_rgt q ξ (Nat.lt_succ_self k)), K_rgt q ξ (Nat.lt_succ_self k), img_eq, smul_smul]
  rcases rgt_unit q ξ k with z | z
  · simp [z]
  · rw [z, mul_one]

/-- The transcript of the completed matrix is the simulated one. -/
theorem run_fill {k N : ℕ} (h : k ≤ N) (X : Matrix ι κ ℝ) : run q (fill (sim q ξ N) X) k = sim q ξ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e1 := fill_left q ξ h X
    have e2 := fill_right q ξ h X
    rw [run, ih (by omega), sim]
    unfold Query.ask Query.draw
    change (fill (sim q ξ N) X)ᵀ *ᵥ (q k).left (sim q ξ k) = ansL (sim q ξ k) ((q k).left (sim q ξ k)) (ξ k).1 at e1
    simp only [e1]
    change putR _ (rgt q ξ k) (_ *ᵥ rgt q ξ k) = _
    rw [e2]; rfl

/-- The left and right directions found on an actual matrix. -/
def left' (X : Matrix ι κ ℝ) (k : ℕ) : ι → ℝ := (q k).left (run q X k)
def right' (X : Matrix ι κ ℝ) (k : ℕ) : κ → ℝ := (q k).right (run q X k) (Xᵀ *ᵥ left' q X k)

theorem left_fill {k N : ℕ} (h : k ≤ N) (X : Matrix ι κ ℝ) : left' q (fill (sim q ξ N) X) k = lft q ξ k := by
  unfold left'; rw [run_fill q ξ h]; rfl

theorem right_fill {k N : ℕ} (h : k < N) (X : Matrix ι κ ℝ) : right' q (fill (sim q ξ N) X) k = rgt q ξ k := by
  unfold right'; rw [left_fill q ξ h.le, run_fill q ξ h.le, fill_left q ξ h]; rfl
end Expose
end GaussianCenters
#print axioms GaussianCenters.Expose.right_fill
