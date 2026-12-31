import AccessRun
import AccessSize
import AccessMesh
import Mathlib.Algebra.Order.Chebyshev
/-! **The exposure of an adaptive sequence of products.** This follows the exposure of the projection-access formalization.
The difference is that the type of each request, forward or backward, may depend on the earlier replies. -/
set_option linter.unusedSectionVars false
open MeasureTheory ProbabilityTheory Matrix
namespace GaussianCenters.Expose
open Access.Exposure (State noise gmat gv Unit0 Valid fill putR putL ansR ansL nrm nrm_unit nrm_scale measurable_nrm measurable_mvec measurable_mmul measurable_mtrans dot_self_nonneg
  map_prod_congr valid_putR valid_putL law_left law_right valid_zero vecMul_right sub_vmv vmv0 Frame0 measurable_entry)
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- One request for a product. A backward request `y` asks for `Xᵀ y`, a forward request `x` asks for `X x`.
At most one of the two is nonzero, and which one may depend on the known part of the matrix. For the analysis
a backward request is followed by the forward request at its answer. -/
structure Query (ι κ : Type*) [Fintype ι] [Fintype κ] where
  y : State ι κ → ι → ℝ
  x : State ι κ → κ → ℝ
  my : Measurable y
  mx : Measurable x
  one : ∀ s, y s = 0 ∨ x s = 0

/-- The new unit direction on the left. -/
noncomputable def Query.left (q : Query ι κ) (s : State ι κ) : ι → ℝ :=
  nrm ((1 - s.1) *ᵥ q.y s)

/-- The new unit direction on the right, after the answer `z` to the left request. -/
noncomputable def Query.right (q : Query ι κ) (s : State ι κ) (z : κ → ℝ) : κ → ℝ :=
  nrm ((1 - s.2.1) *ᵥ (z + q.x s))

/-- Update with the answers of an actual matrix. -/
noncomputable def Query.ask (q : Query ι κ) (s : State ι κ) (X : Matrix ι κ ℝ) : State ι κ :=
  let z := Xᵀ *ᵥ q.left s
  let v := q.right s z
  putR (putL s (q.left s) z) v (X *ᵥ v)

/-- Update with simulated answers from fresh Gaussian vectors. -/
noncomputable def Query.draw (q : Query ι κ) (s : State ι κ) (ξ : (κ → ℝ) × (ι → ℝ)) : State ι κ :=
  let z := ansL s (q.left s) ξ.1
  let v := q.right s z
  putR (putL s (q.left s) z) v (ansR (putL s (q.left s) z) v ξ.2)

section measurability
variable {α : Type*} [MeasurableSpace α] {s : α → State ι κ} {a : α → ι → ℝ} {c : α → κ → ℝ}
  {X : α → Matrix ι κ ℝ}

@[fun_prop] lemma measurable_putR (hs : Measurable s) (hc : Measurable c) (ha : Measurable a) :
    Measurable fun p => putR (s p) (c p) (a p) := by unfold putR; fun_prop

@[fun_prop] lemma measurable_putL (hs : Measurable s) (ha : Measurable a) (hc : Measurable c) :
    Measurable fun p => putL (s p) (a p) (c p) := by unfold putL; fun_prop

@[fun_prop] lemma measurable_ansR (hs : Measurable s) (hc : Measurable c) (ha : Measurable a) :
    Measurable fun p => ansR (s p) (c p) (a p) := by unfold ansR; fun_prop

@[fun_prop] lemma measurable_ansL (hs : Measurable s) (ha : Measurable a) (hc : Measurable c) :
    Measurable fun p => ansL (s p) (a p) (c p) := by unfold ansL; fun_prop

@[fun_prop] lemma measurable_fill' (hs : Measurable s) (hX : Measurable X) :
    Measurable fun p => fill (s p) (X p) := by unfold fill; fun_prop

@[fun_prop] lemma Query.measurable_left (q : Query ι κ) (hs : Measurable s) :
    Measurable fun p => q.left (s p) := by
  have := q.my.comp hs
  unfold Query.left
  exact measurable_nrm.comp (measurable_mvec (by fun_prop) this)

@[fun_prop] lemma Query.measurable_right (q : Query ι κ) (hs : Measurable s) (hc : Measurable c) :
    Measurable fun p => q.right (s p) (c p) := by
  have := q.mx.comp hs
  unfold Query.right
  exact measurable_nrm.comp (measurable_mvec (by fun_prop) (hc.add this))

@[fun_prop] lemma Query.measurable_ask (q : Query ι κ) (hs : Measurable s) (hX : Measurable X) :
    Measurable fun p => q.ask (s p) (X p) := by
  unfold Query.ask; fun_prop

@[fun_prop] lemma Query.measurable_draw (q : Query ι κ) (hs : Measurable s)
    {ξ : α → (κ → ℝ) × (ι → ℝ)} (hξ : Measurable ξ) :
    Measurable fun p => q.draw (s p) (ξ p) := by
  unfold Query.draw; fun_prop

end measurability

lemma proj_nrm {A : Matrix ι ι ℝ} (h : A * A = A) (x : ι → ℝ) :
    A *ᵥ nrm ((1 - A) *ᵥ x) = 0 := by
  rw [nrm, mulVec_smul, mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec, smul_zero]

lemma Query.left_unit (q : Query ι κ) (s : State ι κ) : Unit0 (q.left s) := by
  exact nrm_unit _

lemma Query.left_new (q : Query ι κ) {s : State ι κ} (hs : Valid s) : s.1 *ᵥ q.left s = 0 := by
  exact proj_nrm hs.idemA _

lemma Query.right_unit (q : Query ι κ) (s : State ι κ) (z : κ → ℝ) : Unit0 (q.right s z) :=
  nrm_unit _

lemma Query.right_new (q : Query ι κ) {s : State ι κ} (hs : Valid s) (z : κ → ℝ) :
    s.2.1 *ᵥ q.right s z = 0 := proj_nrm hs.idemC _

lemma Query.valid_draw (q : Query ι κ) {s : State ι κ} (hs : Valid s)
    (ξ : (κ → ℝ) × (ι → ℝ)) : Valid (q.draw s ξ) :=
  valid_putR (valid_putL hs (q.left_unit s) (q.left_new hs) _) (q.right_unit s _)
    (q.right_new hs _) _

/-- One adaptive request to a partially known Gaussian matrix has the simulated law. -/
theorem Query.law (q : Query ι κ) {s : State ι κ} (hs : Valid s) :
    (gmat ι κ).map (fun X => (q.ask s (fill s X), fill s X)) =
      (((gv κ).prod (gv ι)).prod (gmat ι κ)).map
        (fun p => (q.draw s p.1, fill (q.draw s p.1) p.2)) := by
  set b := q.left s with hb
  let F : (κ → ℝ) × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ := fun p =>
    (putR (putL s b p.1) (q.right s p.1) (p.2 *ᵥ q.right s p.1), p.2)
  have hF : Measurable F := by unfold F; fun_prop
  have hL := congrArg (Measure.map F) (law_left hs (q.left_unit s) (q.left_new hs))
  rw [Measure.map_map hF (by fun_prop), Measure.map_map hF (by fun_prop)] at hL
  refine hL.trans ?_
  -- condition on the answer to the left request
  have hassoc : ((gv κ).prod (gv ι)).prod (gmat ι κ) =
      ((gv κ).prod ((gv ι).prod (gmat ι κ))).map MeasurableEquiv.prodAssoc.symm := by
    rw [← (measurePreserving_prodAssoc (gv κ) (gv ι) (gmat ι κ)).map_eq,
      Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
    simp
  have hdraw : Measurable fun p : ((κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
      (q.draw s p.1, fill (q.draw s p.1) p.2) := by fun_prop
  rw [hassoc, Measure.map_map hdraw (MeasurableEquiv.measurable _)]
  refine map_prod_congr (hF.comp (by fun_prop))
    (hdraw.comp (MeasurableEquiv.measurable _)) fun c => ?_
  set s1 := putL s b (ansL s b c) with hs1
  have v1 : Valid s1 := valid_putL hs (q.left_unit s) (q.left_new hs) _
  set v := q.right s (ansL s b c) with hv
  let H : (ι → ℝ) × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ := fun p => (putR s1 v p.1, p.2)
  have hH : Measurable H := by unfold H; fun_prop
  have hvn : s1.2.1 *ᵥ v = 0 := q.right_new hs (ansL s b c)
  have hR := congrArg (Measure.map H) (law_right v1 (q.right_unit s _) hvn)
  rw [Measure.map_map hH (by fun_prop), Measure.map_map hH (by fun_prop)] at hR
  exact hR


/-! ## Complete transcripts -/

/-- Known part of an actual matrix after a number of adaptive requests. -/
noncomputable def run (q : ℕ → Query ι κ) (X : Matrix ι κ ℝ) : ℕ → State ι κ
  | 0 => (0, 0, 0)
  | k + 1 => (q k).ask (run q X k) X

/-- Known part after the same requests, answered from fresh Gaussian vectors. -/
noncomputable def sim (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : ℕ → State ι κ
  | 0 => (0, 0, 0)
  | k + 1 => (q k).draw (sim q ξ k) (ξ k)

@[fun_prop] lemma measurable_run (q : ℕ → Query ι κ) (k : ℕ) :
    Measurable fun X => run q X k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => simp only [run]; fun_prop

@[fun_prop] lemma measurable_sim (q : ℕ → Query ι κ) (k : ℕ) :
    Measurable fun ξ => sim q ξ k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => simp only [sim]; fun_prop

lemma valid_zero : Valid ((0, 0, 0) : State ι κ) := ⟨by simp, by simp, by simp, by simp, by simp⟩

lemma valid_sim (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (k : ℕ) :
    Valid (sim q ξ k) := by
  induction k with
  | zero => exact valid_zero
  | succ k ih => exact (q k).valid_draw ih _

/-- The simulated state uses only the noise of earlier requests. -/
lemma sim_congr (q : ℕ → Query ι κ) {ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ)} {k : ℕ}
    (h : ∀ l < k, ξ l = ζ l) : sim q ξ k = sim q ζ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sim]
    rw [ih fun l hl => h l (hl.trans (Nat.lt_succ_self k)), h k (Nat.lt_succ_self k)]

/-- Earlier transcripts are independent of the next Gaussian vectors. -/
lemma law_sim_noise (q : ℕ → Query ι κ) (k : ℕ) :
    (noise ι κ).map (fun ξ => (sim q ξ k, ξ k)) =
      ((noise ι κ).map fun ξ => sim q ξ k).prod ((gv κ).prod (gv ι)) := by
  have hind : iIndepFun (fun k (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) => ξ k) (noise ι κ) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (gv κ).prod (gv ι))
      (X := fun _ x => x) (fun _ => measurable_id)
  have h := hind.indepFun_finset (Finset.range k) {k} (by simp) (fun _ => measurable_pi_apply _)
  let E : ((l : Finset.range k) → (κ → ℝ) × (ι → ℝ)) → ℕ → (κ → ℝ) × (ι → ℝ) :=
    fun z l => if h : l ∈ Finset.range k then z ⟨l, h⟩ else 0
  have hE : Measurable E := by
    refine measurable_pi_iff.2 fun l => ?_
    by_cases hl : l ∈ Finset.range k
    · have : (fun z : (l : Finset.range k) → (κ → ℝ) × (ι → ℝ) => E z l) = fun z => z ⟨l, hl⟩ := by
        funext z; simp only [E, dif_pos hl]
      rw [this]; exact measurable_pi_apply _
    · have : (fun z : (l : Finset.range k) → (κ → ℝ) × (ι → ℝ) => E z l) = fun _ => 0 := by
        funext z; simp only [E, dif_neg hl]
      rw [this]; exact measurable_const
  have hlast : Measurable fun z : (l : ({k} : Finset ℕ)) → (κ → ℝ) × (ι → ℝ) =>
      z ⟨k, by simp⟩ := measurable_pi_apply _
  have h2 := h.comp (φ := fun z => sim q (E z) k) ((measurable_sim q k).comp hE) hlast
  have h3 : IndepFun (fun ξ => sim q ξ k) (fun ξ => ξ k) (noise ι κ) := by
    have e : (fun ξ => sim q ξ k) =
        (fun z => sim q (E z) k) ∘ fun ξ (i : Finset.range k) => ξ i := by
      funext ξ
      refine sim_congr q fun l hl => ?_
      simp [E, hl]
    rw [e]
    exact h2
  rw [indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
    (measurable_pi_apply k).aemeasurable] at h3
  rw [h3]
  congr 1
  exact Measure.infinitePi_map_eval (fun _ : ℕ => (gv κ).prod (gv ι)) k

lemma run_joint (q : ℕ → Query ι κ) (k : ℕ) :
    (gmat ι κ).map (fun X => (run q X k, X)) =
      ((noise ι κ).prod (gmat ι κ)).map (fun p => (sim q p.1 k, fill (sim q p.1 k) p.2)) := by
  induction k with
  | zero =>
    have h : (fun p : (ℕ → (κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
        (sim q p.1 0, fill (sim q p.1 0) p.2)) =
        (fun X : Matrix ι κ ℝ => (run q X 0, X)) ∘ Prod.snd := by
      funext p; simp [sim, run, fill]
    rw [h, ← Measure.map_map (by fun_prop) measurable_snd]
    congr 1
    exact (measurePreserving_snd (μ := noise ι κ) (ν := gmat ι κ)).map_eq.symm
  | succ k ih =>
    let F : State ι κ × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ :=
      fun p => ((q k).ask p.1 p.2, p.2)
    have hF : Measurable F := by unfold F; fun_prop
    have h1 := congrArg (Measure.map F) ih
    rw [Measure.map_map hF (by fun_prop), Measure.map_map hF (by fun_prop)] at h1
    refine Eq.trans h1 ?_
    let Ψ : (State ι κ × ((κ → ℝ) × (ι → ℝ))) × Matrix ι κ ℝ → State ι κ × Matrix ι κ ℝ :=
      fun p => ((q k).draw p.1.1 p.1.2, fill ((q k).draw p.1.1 p.1.2) p.2)
    have hΨ : Measurable Ψ := by unfold Ψ; fun_prop
    let ν := (gv κ).prod (gv ι)
    -- apply the law of one request for every fixed earlier transcript
    have e1 : ((noise ι κ).prod (gmat ι κ)).map
        (F ∘ fun p => (sim q p.1 k, fill (sim q p.1 k) p.2)) =
        ((noise ι κ).prod (ν.prod (gmat ι κ))).map
          (fun p => Ψ ((sim q p.1 k, p.2.1), p.2.2)) :=
      map_prod_congr (hF.comp (by fun_prop)) (hΨ.comp (by fun_prop))
        fun ξ => (q k).law (valid_sim q ξ k)
    have e2 : ((noise ι κ).prod (ν.prod (gmat ι κ))) =
        (((noise ι κ).prod ν).prod (gmat ι κ)).map MeasurableEquiv.prodAssoc :=
      (measurePreserving_prodAssoc _ _ _).map_eq.symm
    have e3 : (((noise ι κ).map fun ξ => sim q ξ k).prod ν).prod (gmat ι κ) =
        (((noise ι κ).prod ν).prod (gmat ι κ)).map
          (Prod.map (Prod.map (fun ξ => sim q ξ k) id) id) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id,
        ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    have e4 : ((noise ι κ).map fun ξ => (sim q ξ k, ξ k)).prod (gmat ι κ) =
        ((noise ι κ).prod (gmat ι κ)).map (Prod.map (fun ξ => (sim q ξ k, ξ k)) id) := by
      rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
    have e5 : ((noise ι κ).prod (gmat ι κ)).map
        (fun p => (sim q p.1 (k + 1), fill (sim q p.1 (k + 1)) p.2)) =
        (((noise ι κ).map fun ξ => (sim q ξ k, ξ k)).prod (gmat ι κ)).map Ψ := by
      rw [e4, Measure.map_map hΨ (by fun_prop)]
      rfl
    have hg : Measurable fun p : (ℕ → (κ → ℝ) × (ι → ℝ)) × ((κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
        Ψ ((sim q p.1 k, p.2.1), p.2.2) := hΨ.comp (by fun_prop)
    rw [e1, e5, law_sim_noise, e3, e2, Measure.map_map hΨ (by fun_prop),
      Measure.map_map hg (MeasurableEquiv.measurable _)]
    rfl

/-- The known part of the actual matrix has exactly the simulated law. -/
theorem run_law (q : ℕ → Query ι κ) (k : ℕ) :
    (gmat ι κ).map (fun X => run q X k) = (noise ι κ).map fun ξ => sim q ξ k := by
  have h := congrArg (Measure.map Prod.fst) (run_joint q k)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map measurable_fst
    (by fun_prop)] at h
  refine Eq.trans h ?_
  have e : (Prod.fst ∘ fun p : (ℕ → (κ → ℝ) × (ι → ℝ)) × Matrix ι κ ℝ =>
      (sim q p.1 k, fill (sim q p.1 k) p.2)) = (fun ξ => sim q ξ k) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (by fun_prop) measurable_fst]
  congr 1
  exact (measurePreserving_fst (μ := noise ι κ) (ν := gmat ι κ)).map_eq


/-! ## The transcript as Gaussian columns and shifts -/

/-- Everything known about the matrix is carried by the known right directions. -/
def Closed (s : State ι κ) : Prop := s.2.2 * (1 - s.2.1) = 0

lemma Closed.mulVec_eq_zero {s : State ι κ} (h : Closed s) {v : κ → ℝ} (hv : s.2.1 *ᵥ v = 0) :
    s.2.2 *ᵥ v = 0 := by
  have h1 := congrArg (fun M => M *ᵥ v) h
  simpa [← mulVec_mulVec, sub_mulVec, hv] using h1

/-- New part of the answer to a backward request. -/
noncomputable def Query.fresh (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : κ → ℝ :=
  (q.left s ⬝ᵥ q.left s) • ((1 - s.2.1) *ᵥ c)

/-- Its length. -/
noncomputable def Query.len (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : ℝ :=
  √(q.fresh s c ⬝ᵥ q.fresh s c)

/-- The new right direction in one simulated request. -/
noncomputable def Query.dir (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : κ → ℝ :=
  q.right s (ansL s (q.left s) c)

/-- The image of the new right direction in one simulated request. -/
noncomputable def Query.img (q : Query ι κ) (s : State ι κ) (ξ : (κ → ℝ) × (ι → ℝ)) : ι → ℝ :=
  ansR (putL s (q.left s) (ansL s (q.left s) ξ.1)) (q.dir s ξ.1) ξ.2

lemma Query.fresh_eq (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s) (c : κ → ℝ) :
    q.fresh s c = q.len s c • q.dir s c := by
  have h0 : (1 - s.2.1) * s.2.2ᵀ = 0 := by
    have := congrArg transpose hc
    simpa [transpose_mul, transpose_sub, hs.symC] using this
  have h2 : (1 - s.2.1) * (1 - s.2.1) = 1 - s.2.1 := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hs.idemC, sub_self, sub_zero]
  have h1 : (1 - s.2.1) *ᵥ (ansL s (q.left s) c) = q.fresh s c := by
    rw [ansL, mulVec_add, mulVec_mulVec, h0, zero_mulVec, zero_add, mulVec_smul, mulVec_mulVec,
      h2, Query.fresh]
  rcases q.one s with hb | hb
  · have : q.left s = 0 := by simp [Query.left, hb, nrm]
    simp [Query.len, Query.fresh, this]
  · rw [Query.dir, Query.right, hb, add_zero, h1, Query.len, nrm_scale]

lemma Query.dir_unit (q : Query ι κ) (s : State ι κ) (c : κ → ℝ) : Unit0 (q.dir s c) :=
  q.right_unit s _

lemma Query.dir_new (q : Query ι κ) {s : State ι κ} (hs : Valid s) (c : κ → ℝ) :
    s.2.1 *ᵥ q.dir s c = 0 := q.right_new hs _

/-- The answer is a shift along the new left direction plus a fresh Gaussian column. -/
lemma Query.img_eq (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s)
    (ξ : (κ → ℝ) × (ι → ℝ)) :
    q.img s ξ = (q.dir s ξ.1 ⬝ᵥ q.dir s ξ.1) •
      (q.len s ξ.1 • q.left s + (1 - (s.1 + vecMulVec (q.left s) (q.left s))) *ᵥ ξ.2) := by
  have h1 : ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s = q.fresh s ξ.1 := by
    rw [ansL, add_sub_cancel_left, Query.fresh]
  have h2 : (putL s (q.left s) (ansL s (q.left s) ξ.1)).2.2 *ᵥ q.dir s ξ.1 =
      (q.dir s ξ.1 ⬝ᵥ q.dir s ξ.1) • (q.len s ξ.1 • q.left s) := by
    simp only [putL]
    rw [h1, add_mulVec, hc.mulVec_eq_zero (q.dir_new hs _), zero_add, q.fresh_eq hs hc,
      vecMulVec_mulVec, smul_dotProduct]
    ext i
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    ring
  rw [Query.img, ansR, h2, smul_add]
  rfl

lemma Query.draw_eq (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s)
    (ξ : (κ → ℝ) × (ι → ℝ)) :
    q.draw s ξ = (s.1 + vecMulVec (q.left s) (q.left s),
      s.2.1 + vecMulVec (q.dir s ξ.1) (q.dir s ξ.1),
      s.2.2 + vecMulVec (q.img s ξ) (q.dir s ξ.1)) := by
  have h1 : ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s = q.fresh s ξ.1 := by
    rw [ansL, add_sub_cancel_left, Query.fresh]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change s.2.2 + vecMulVec (q.left s) (ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s) +
    vecMulVec (q.img s ξ - (s.2.2 + vecMulVec (q.left s)
      (ansL s (q.left s) ξ.1 - s.2.2ᵀ *ᵥ q.left s)) *ᵥ q.dir s ξ.1) (q.dir s ξ.1) = _
  rw [h1, q.fresh_eq hs hc, add_mulVec, hc.mulVec_eq_zero (q.dir_new hs _), zero_add,
    vecMulVec_mulVec, smul_dotProduct, op_smul_eq_smul]
  have hu := (q.dir_unit s ξ.1).smul_self
  set v := q.dir s ξ.1
  set t := q.len s ξ.1
  have hu' : ∀ j, (v ⬝ᵥ v) * v j = v j := fun j => congrFun hu j
  ext i j
  simp only [Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (-(q.left s i * t)) * hu' j

lemma Query.closed_draw (q : Query ι κ) {s : State ι κ} (hs : Valid s) (hc : Closed s)
    (ξ : (κ → ℝ) × (ι → ℝ)) : Closed (q.draw s ξ) := by
  have hv := q.dir_new hs ξ.1
  have hu := q.dir_unit s ξ.1
  rw [q.draw_eq hs hc, Closed]
  set v := q.dir s ξ.1
  have h1 : s.2.2 * vecMulVec v v = 0 := by
    rw [mul_vecMulVec, hc.mulVec_eq_zero hv, zero_vecMulVec]
  have h2 : vecMulVec (q.img s ξ) v * s.2.1 = 0 := by
    rw [vecMulVec_mul, vecMul_right hs hv, vmv0]
  calc (s.2.2 + vecMulVec (q.img s ξ) v) * (1 - (s.2.1 + vecMulVec v v))
      = s.2.2 * (1 - s.2.1) - s.2.2 * vecMulVec v v + (vecMulVec (q.img s ξ) v
        - vecMulVec (q.img s ξ) v * s.2.1 - vecMulVec (q.img s ξ) v * vecMulVec v v) := by mat_abel
    _ = 0 := by rw [show s.2.2 * (1 - s.2.1) = 0 from hc, h1, h2, sub_vmv hu]; simp

section path
variable (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ))

/-- Left direction, right direction, image and shift length at each simulated request. -/
noncomputable def lft (k : ℕ) : ι → ℝ := (q k).left (sim q ξ k)
noncomputable def rgt (k : ℕ) : κ → ℝ := (q k).dir (sim q ξ k) (ξ k).1
noncomputable def img (k : ℕ) : ι → ℝ := (q k).img (sim q ξ k) (ξ k)
noncomputable def len (k : ℕ) : ℝ := (q k).len (sim q ξ k) (ξ k).1

lemma closed_sim (k : ℕ) : Closed (sim q ξ k) := by
  induction k with
  | zero => simp [sim, Closed]
  | succ k ih => exact (q k).closed_draw (valid_sim q ξ k) ih _

lemma sim_eq (k : ℕ) : sim q ξ k =
    (∑ l ∈ Finset.range k, vecMulVec (lft q ξ l) (lft q ξ l),
      ∑ l ∈ Finset.range k, vecMulVec (rgt q ξ l) (rgt q ξ l),
      ∑ l ∈ Finset.range k, vecMulVec (img q ξ l) (rgt q ξ l)) := by
  induction k with
  | zero => simp [sim]
  | succ k ih =>
    have h := (q k).draw_eq (valid_sim q ξ k) (closed_sim q ξ k) (ξ k)
    rw [sim, h]
    simp only [Finset.sum_range_succ]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (· + vecMulVec (lft q ξ k) (lft q ξ k)) (congrArg Prod.fst ih)
    · exact congrArg (· + vecMulVec (rgt q ξ k) (rgt q ξ k)) (congrArg (fun s => s.2.1) ih)
    · exact congrArg (· + vecMulVec (img q ξ k) (rgt q ξ k)) (congrArg (fun s => s.2.2) ih)

lemma sim_A (k : ℕ) : (sim q ξ k).1 =
    ∑ l ∈ Finset.range k, vecMulVec (lft q ξ l) (lft q ξ l) := congrArg Prod.fst (sim_eq q ξ k)

lemma sim_C (k : ℕ) : (sim q ξ k).2.1 =
    ∑ l ∈ Finset.range k, vecMulVec (rgt q ξ l) (rgt q ξ l) :=
  congrArg (fun s => s.2.1) (sim_eq q ξ k)

lemma sim_K (k : ℕ) : (sim q ξ k).2.2 =
    ∑ l ∈ Finset.range k, vecMulVec (img q ξ l) (rgt q ξ l) :=
  congrArg (fun s => s.2.2) (sim_eq q ξ k)

lemma lft_unit (k : ℕ) : Unit0 (lft q ξ k) := (q k).left_unit _
lemma rgt_unit (k : ℕ) : Unit0 (rgt q ξ k) := (q k).dir_unit _ _

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma orthogonal_of_new {κ : Type*} [Fintype κ] {v : ℕ → κ → ℝ} {k : ℕ}
    (h : (∑ l ∈ Finset.range k, vecMulVec (v l) (v l)) *ᵥ v k = 0) {l : ℕ} (hl : l < k) :
    v l ⬝ᵥ v k = 0 := by
  have h1 : v k ⬝ᵥ ((∑ l ∈ Finset.range k, vecMulVec (v l) (v l)) *ᵥ v k) =
      ∑ l ∈ Finset.range k, (v l ⬝ᵥ v k) ^ 2 := by
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm (v k)]
    ring
  rw [h, dotProduct_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => sq_nonneg (v l ⬝ᵥ v k)).1 h1.symm l
    (Finset.mem_range.2 hl)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

lemma lft_orthogonal {k l : ℕ} (h : l ≠ k) : lft q ξ l ⬝ᵥ lft q ξ k = 0 := by
  have H : ∀ {l k : ℕ}, l < k → lft q ξ l ⬝ᵥ lft q ξ k = 0 := by
    intro l k hl
    refine orthogonal_of_new ?_ hl
    have := (q k).left_new (valid_sim q ξ k)
    rw [← sim_A]
    exact this
  rcases lt_or_gt_of_ne h with h | h
  · exact H h
  · rw [dotProduct_comm]; exact H h

lemma rgt_orthogonal {k l : ℕ} (h : l ≠ k) : rgt q ξ l ⬝ᵥ rgt q ξ k = 0 := by
  have H : ∀ {l k : ℕ}, l < k → rgt q ξ l ⬝ᵥ rgt q ξ k = 0 := by
    intro l k hl
    refine orthogonal_of_new ?_ hl
    have := (q k).dir_new (valid_sim q ξ k) (ξ k).1
    rw [← sim_C]
    exact this
  rcases lt_or_gt_of_ne h with h | h
  · exact H h
  · rw [dotProduct_comm]; exact H h

/-- Each answer is an orthogonal shift plus a fresh Gaussian column, up to the projection
onto the left directions known so far. -/
theorem img_eq (k : ℕ) : img q ξ k = (rgt q ξ k ⬝ᵥ rgt q ξ k) •
    (len q ξ k • lft q ξ k + ((ξ k).2 -
      ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) • lft q ξ l)) := by
  have h := (q k).img_eq (valid_sim q ξ k) (closed_sim q ξ k) (ξ k)
  rw [img, h]
  congr 2
  rw [sub_mulVec, one_mulVec]
  congr 1
  have h2 : (sim q ξ k).1 + vecMulVec ((q k).left (sim q ξ k)) ((q k).left (sim q ξ k)) =
      ∑ l ∈ Finset.range (k + 1), vecMulVec (lft q ξ l) (lft q ξ l) := by
    rw [Finset.sum_range_succ, lft]
    rw [sim_A]
  rw [h2, sum_mulVec]
  exact Finset.sum_congr rfl fun l _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]

end path


section adapted

@[fun_prop] lemma measurable_lft (q : ℕ → Query ι κ) (k : ℕ) : Measurable fun ξ => lft q ξ k := by
  unfold lft; fun_prop

@[fun_prop] lemma measurable_rgt (q : ℕ → Query ι κ) (k : ℕ) : Measurable fun ξ => rgt q ξ k := by
  unfold rgt Query.dir; fun_prop

lemma lft_congr (q : ℕ → Query ι κ) {ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ)} {k : ℕ}
    (h : ∀ l < k, ξ l = ζ l) : lft q ξ k = lft q ζ k := by
  rw [lft, lft, sim_congr q h]

lemma rgt_congr (q : ℕ → Query ι κ) {ξ ζ : ℕ → (κ → ℝ) × (ι → ℝ)} {k : ℕ}
    (h : ∀ l ≤ k, ξ l = ζ l) : rgt q ξ k = rgt q ζ k := by
  rw [rgt, rgt, sim_congr q fun l hl => h l hl.le, h k le_rfl]

lemma frame_lft (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : Frame0 (lft q ξ) :=
  ⟨lft_unit q ξ, fun _ _ h => lft_orthogonal q ξ h⟩

lemma frame_rgt (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) : Frame0 (rgt q ξ) :=
  ⟨rgt_unit q ξ, fun _ _ h => rgt_orthogonal q ξ h⟩

lemma len_nonneg (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (k : ℕ) : 0 ≤ len q ξ k :=
  Real.sqrt_nonneg _

/-- The squared length of a shift. -/
lemma len_sq (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ)) (k : ℕ) (h : lft q ξ k ≠ 0) :
    len q ξ k ^ 2 = (ξ k).1 ⬝ᵥ (ξ k).1 -
      ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 := by
  have h1 : (q k).left (sim q ξ k) ⬝ᵥ (q k).left (sim q ξ k) = 1 :=
    (lft_unit q ξ k).resolve_left h
  have h2 : (q k).fresh (sim q ξ k) (ξ k).1 =
      (ξ k).1 - ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) • rgt q ξ l := by
    rw [Query.fresh, h1, one_smul, sub_mulVec, one_mulVec, sim_C, sum_mulVec]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]
  rw [len, Query.len, Real.sq_sqrt (dot_self_nonneg _), h2]
  have h3 := (frame_rgt q ξ).sq_sum (Finset.range k) fun l => rgt q ξ l ⬝ᵥ (ξ k).1
  have h4 : ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 * (rgt q ξ l ⬝ᵥ rgt q ξ l) =
      ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases rgt_unit q ξ l with h | h
    · simp [h]
    · rw [h, mul_one]
  rw [h4] at h3
  have h5 : (ξ k).1 ⬝ᵥ ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) • rgt q ξ l =
      ∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) ^ 2 := by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (ξ k).1, sq]
  have h6 := (dotProduct_comm (∑ l ∈ Finset.range k, (rgt q ξ l ⬝ᵥ (ξ k).1) • rgt q ξ l)
    (ξ k).1).trans h5
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h3, h5, h6]
  ring


end adapted

/-! ## What has been revealed stays fixed -/

/-- A matrix agreeing with a state on its known left and right directions. -/
def Fits (s : State ι κ) (M : Matrix ι κ ℝ) : Prop :=
  M * s.2.1 = s.2.2 * s.2.1 ∧ s.1 * M = s.1 * s.2.2

lemma Fits.right {s : State ι κ} {M : Matrix ι κ ℝ} (h : Fits s M) {v : κ → ℝ}
    (hv : s.2.1 *ᵥ v = v) : M *ᵥ v = s.2.2 *ᵥ v := by
  rw [← hv, mulVec_mulVec, mulVec_mulVec, h.1]

lemma Fits.left {s : State ι κ} (hs : Valid s) {M : Matrix ι κ ℝ} (h : Fits s M) {b : ι → ℝ}
    (hb : s.1 *ᵥ b = b) : Mᵀ *ᵥ b = s.2.2ᵀ *ᵥ b := by
  have h1 := congrArg transpose h.2
  rw [transpose_mul, transpose_mul, hs.symA] at h1
  rw [← hb, mulVec_mulVec, mulVec_mulVec, h1]

section path
variable (q : ℕ → Query ι κ) (ξ : ℕ → (κ → ℝ) × (ι → ℝ))

lemma gram_mulVec {κ : Type*} [Fintype κ] {v : ℕ → κ → ℝ} (h : Frame0 v) {l k : ℕ} (hl : l < k) :
    (∑ i ∈ Finset.range k, vecMulVec (v i) (v i)) *ᵥ v l = v l := by
  rw [sum_mulVec, Finset.sum_eq_single l]
  · rw [vecMulVec_mulVec, op_smul_eq_smul, (h.unit l).smul_self]
  · intro i _ hi
    rw [vecMulVec_mulVec, h.orth l i hi]; simp
  · exact fun h1 => absurd (Finset.mem_range.2 hl) h1

lemma C_rgt {l k : ℕ} (hl : l < k) : (sim q ξ k).2.1 *ᵥ rgt q ξ l = rgt q ξ l := by
  rw [sim_C]; exact gram_mulVec (frame_rgt q ξ) hl

lemma A_lft {l k : ℕ} (hl : l < k) : (sim q ξ k).1 *ᵥ lft q ξ l = lft q ξ l := by
  rw [sim_A]; exact gram_mulVec (frame_lft q ξ) hl

lemma C_mul {l k : ℕ} (h : l ≤ k) :
    (sim q ξ k).2.1 * (sim q ξ l).2.1 = (sim q ξ l).2.1 := by
  rw [sim_C q ξ l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_vecMulVec, C_rgt q ξ ((Finset.mem_range.1 hi).trans_le h)]

lemma A_mul {l k : ℕ} (h : l ≤ k) : (sim q ξ k).1 * (sim q ξ l).1 = (sim q ξ l).1 := by
  rw [sim_A q ξ l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_vecMulVec, A_lft q ξ ((Finset.mem_range.1 hi).trans_le h)]

lemma A_mul' {l k : ℕ} (h : l ≤ k) : (sim q ξ l).1 * (sim q ξ k).1 = (sim q ξ l).1 := by
  have h1 := congrArg transpose (A_mul q ξ h)
  rwa [transpose_mul, (valid_sim q ξ l).symA, (valid_sim q ξ k).symA] at h1

lemma K_rgt {l k : ℕ} (hl : l < k) :
    (sim q ξ k).2.2 *ᵥ rgt q ξ l = (rgt q ξ l ⬝ᵥ rgt q ξ l) • img q ξ l := by
  rw [sim_K, sum_mulVec, Finset.sum_eq_single l]
  · rw [vecMulVec_mulVec, op_smul_eq_smul]
  · intro i _ hi
    rw [vecMulVec_mulVec, rgt_orthogonal q ξ hi]; simp
  · exact fun h1 => absurd (Finset.mem_range.2 hl) h1

/-- Images found later are orthogonal to the left directions known before. -/
lemma lft_img {l k : ℕ} (h : l ≤ k) : lft q ξ l ⬝ᵥ img q ξ k = (rgt q ξ k ⬝ᵥ rgt q ξ k) *
    (len q ξ k * (lft q ξ l ⬝ᵥ lft q ξ k)) := by
  rw [img_eq, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_sub, dotProduct_sum,
    Finset.sum_eq_single l]
  · rw [dotProduct_smul]
    simp only [smul_eq_mul]
    rcases lft_unit q ξ l with h1 | h1
    · simp [h1]
    · rw [h1]; ring
  · intro i _ hi
    rw [dotProduct_smul, lft_orthogonal q ξ hi.symm, smul_zero]
  · exact fun h1 => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) h1

lemma A_img {l k : ℕ} (h : l ≤ k) : (sim q ξ l).1 *ᵥ img q ξ k = 0 := by
  rw [sim_A, sum_mulVec]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h1 : i < k := (Finset.mem_range.1 hi).trans_le h
  rw [vecMulVec_mulVec, lft_img q ξ h1.le, lft_orthogonal q ξ h1.ne]
  simp

/-- Later known parts agree with an earlier state. -/
lemma fits_sim {l k : ℕ} (h : l ≤ k) : Fits (sim q ξ l) (sim q ξ k).2.2 := by
  constructor
  · rw [sim_C q ξ l, Matrix.mul_sum, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [mul_vecMulVec, mul_vecMulVec, K_rgt q ξ hi', K_rgt q ξ (hi'.trans_le h)]
  · rw [sim_K q ξ k, sim_K q ξ l, ← Finset.sum_range_add_sum_Ico _ h, Matrix.mul_add]
    conv_rhs => rw [← add_zero ((sim q ξ l).1 * _)]
    congr 1
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_vecMulVec, A_img q ξ (Finset.mem_Ico.1 hi).1, zero_vecMulVec]

/-- The completed matrix agrees with every state. -/
lemma fits_fill {l k : ℕ} (h : l ≤ k) (X : Matrix ι κ ℝ) :
    Fits (sim q ξ l) (fill (sim q ξ k) X) := by
  obtain ⟨h1, h2⟩ := fits_sim q ξ h
  constructor
  · have h3 : (1 - (sim q ξ k).2.1) * (sim q ξ l).2.1 = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, C_mul q ξ h, sub_self]
    rw [fill, Matrix.add_mul, h1, Matrix.mul_assoc _ _ (sim q ξ l).2.1, h3, Matrix.mul_zero,
      add_zero]
  · have h3 : (sim q ξ l).1 * (1 - (sim q ξ k).1) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, A_mul' q ξ h, sub_self]
    rw [fill, Matrix.mul_add, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]

/-- A forward request lies in the known right span afterwards. -/
lemma asked_right {l k : ℕ} (hl : l < k) :
    (sim q ξ k).2.1 *ᵥ (q l).x (sim q ξ l) = (q l).x (sim q ξ l) := by
  rcases (q l).one (sim q ξ l) with hb | hb
  swap
  · rw [hb, mulVec_zero]
  set x := (q l).x (sim q ξ l) with hx
  have h1 : rgt q ξ l = nrm ((1 - (sim q ξ l).2.1) *ᵥ x) := by
    have h0 : (q l).left (sim q ξ l) = 0 := by simp [Query.left, hb, nrm]
    simp [rgt, Query.dir, Query.right, h0, ansL, hx]
  set z := (1 - (sim q ξ l).2.1) *ᵥ x with hz
  have h2 : x = (sim q ξ l).2.1 *ᵥ x + √(z ⬝ᵥ z) • rgt q ξ l := by
    rw [h1, nrm_scale, hz, sub_mulVec, one_mulVec, add_sub_cancel]
  conv_lhs => rw [h2]
  rw [mulVec_add, mulVec_smul, C_rgt q ξ hl, mulVec_mulVec, C_mul q ξ hl.le, ← h2]

/-- A backward request lies in the known left span afterwards. -/
lemma asked_left {l k : ℕ} (hl : l < k) :
    (sim q ξ k).1 *ᵥ (q l).y (sim q ξ l) = (q l).y (sim q ξ l) := by
  set y := (q l).y (sim q ξ l) with hy
  have h1 : lft q ξ l = nrm ((1 - (sim q ξ l).1) *ᵥ y) := rfl
  set z := (1 - (sim q ξ l).1) *ᵥ y with hz
  have h2 : y = (sim q ξ l).1 *ᵥ y + √(z ⬝ᵥ z) • lft q ξ l := by
    rw [h1, nrm_scale, hz, sub_mulVec, one_mulVec, add_sub_cancel]
  conv_lhs => rw [h2]
  rw [mulVec_add, mulVec_smul, A_lft q ξ hl, mulVec_mulVec, A_mul q ξ hl.le, ← h2]

end path

end GaussianCenters.Expose
#print axioms GaussianCenters.Expose.run_joint
#print axioms GaussianCenters.Expose.fits_fill
