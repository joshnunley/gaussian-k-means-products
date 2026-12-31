import Mathlib
/-! **Measurable choice** from a closed relation with values in a compact set. -/
open Set Filter
open scoped Topology
noncomputable section
namespace GaussianCenters

/-- The projection of a closed relation along a compact factor is closed. -/
theorem shadow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {K : Set Y} (hK : IsCompact K) {C : Set (X × Y)} (hC : IsClosed C) (h : ∀ p ∈ C, p.2 ∈ K) :
    IsClosed {x | ∃ y, (x, y) ∈ C} := by
  have := isCompact_iff_compactSpace.mp hK
  have c : IsClosed ((fun p : X × K => (p.1, (p.2 : Y))) ⁻¹' C) := hC.preimage (by fun_prop)
  have m := isClosedMap_fst_of_compactSpace (X := X) (Y := K) _ c
  convert m using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩; exact ⟨(x, ⟨y, h _ hy⟩), hy, rfl⟩
  · rintro ⟨⟨x', y⟩, hy, rfl⟩; exact ⟨y, hy⟩

/-- **Choice, one coordinate at a time.** -/
theorem choose_box (N : ℕ) : ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (C : Set (X × (Fin N → ℝ))) (_ : IsClosed C) (B : ℝ) (_ : ∀ p ∈ C, ∀ i, p.2 i ∈ Icc (-B) B),
    ∃ g : X → Fin N → ℝ, Measurable g ∧ ∀ x, (∃ y, (x, y) ∈ C) → (x, g x) ∈ C := by
  induction N with
  | zero => exact fun C _ B _ => ⟨fun _ => 0, measurable_const, fun x ⟨y, hy⟩ => by rwa [Subsingleton.elim (0 : Fin 0 → ℝ) y]⟩
  | succ N ih =>
    intro X _ _ _ _ C hC B hB
    have comp : IsCompact (Set.pi univ fun _ : Fin (N + 1) => Icc (-B) B) := isCompact_univ_pi fun _ => isCompact_Icc
    have inbox (p) (hp : p ∈ C) : p.2 ∈ Set.pi univ fun _ : Fin (N + 1) => Icc (-B) B := fun i _ => hB p hp i
    -- the smallest first coordinate
    let S (x : X) : Set ℝ := {s | ∃ y, (x, y) ∈ C ∧ y 0 = s}
    let m (x : X) : ℝ := sInf (S x)
    have att (x : X) (hx : ∃ y, (x, y) ∈ C) : m x ∈ S x := by
      have cs : IsCompact (S x) := by
        have c1 : IsClosed {y | (x, y) ∈ C} := hC.preimage (by fun_prop)
        have c2 : IsCompact {y | (x, y) ∈ C} := comp.of_isClosed_subset c1 fun y hy => inbox _ hy
        exact c2.image (continuous_apply (0 : Fin (N + 1)))
      obtain ⟨y, hy⟩ := hx
      exact cs.sInf_mem ⟨y 0, y, hy, rfl⟩
    have low (x : X) {y} (hy : (x, y) ∈ C) : m x ≤ y 0 := csInf_le ⟨-B, by rintro _ ⟨z, hz, rfl⟩; exact (hB _ hz 0).1⟩ ⟨y, hy, rfl⟩
    have dom : MeasurableSet {x | ∃ y, (x, y) ∈ C} := (shadow comp hC inbox).measurableSet
    have mm : Measurable m := by
      refine measurable_of_Iic fun t => ?_
      have c : IsClosed {x | ∃ y, (x, y) ∈ C ∩ {p : X × (Fin (N + 1) → ℝ) | p.2 0 ≤ t}} :=
        shadow comp (hC.inter (isClosed_le (by fun_prop) continuous_const)) fun p hp => inbox p hp.1
      have e : m ⁻¹' Iic t = {x | ∃ y, (x, y) ∈ C ∩ {p : X × (Fin (N + 1) → ℝ) | p.2 0 ≤ t}} ∪ ({x | ∃ y, (x, y) ∈ C}ᶜ ∩ {_x | (0:ℝ) ≤ t}) := by
        ext x
        by_cases hx : ∃ y, (x, y) ∈ C
        · obtain ⟨y, hy, e⟩ := att x hx
          constructor
          · intro h; exact Or.inl ⟨y, hy, by change y 0 ≤ t; rw [e]; exact h⟩
          · rintro (⟨z, hz, zt⟩ | ⟨n, _⟩)
            · exact (low x hz).trans zt
            · exact absurd hx n
        · have z : m x = 0 := by
            have : S x = ∅ := by
              ext s; constructor
              · rintro ⟨y, hy, _⟩; exact hx ⟨y, hy⟩
              · exact fun h => h.elim
            change sInf (S x) = 0
            rw [this, Real.sInf_empty]
          constructor
          · intro h; refine Or.inr ⟨hx, ?_⟩; change m x ≤ t at h; rw [z] at h; exact h
          · rintro (⟨y, hy, _⟩ | ⟨_, h⟩)
            · exact absurd ⟨y, hy⟩ hx
            · change m x ≤ t; rw [z]; exact h
      rw [e]
      exact c.measurableSet.union (dom.compl.inter (MeasurableSet.const _))
    -- the remaining coordinates
    let C' : Set ((X × ℝ) × (Fin N → ℝ)) := {q | (q.1.1, (Fin.cons q.1.2 q.2 : Fin (N + 1) → ℝ)) ∈ C}
    have hC' : IsClosed C' := hC.preimage (by
      refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; fun_prop
      · simp only [Fin.cons_succ]; fun_prop)
    obtain ⟨g, mg, hg⟩ := ih C' hC' B fun p hp i => by simpa using hB _ hp i.succ
    refine ⟨fun x => Fin.cons (m x) (g (x, m x)), ?_, fun x hx => ?_⟩
    · refine measurable_pi_lambda _ fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using mm
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply j).comp (mg.comp (measurable_id.prodMk mm))
    · obtain ⟨y, hy, e⟩ := att x hx
      refine hg (x, m x) ⟨Fin.tail y, ?_⟩
      change (x, (Fin.cons (m x) (Fin.tail y) : Fin (N + 1) → ℝ)) ∈ C
      rw [← e, Fin.cons_self_tail]; exact hy
end GaussianCenters
#print axioms GaussianCenters.choose_box
