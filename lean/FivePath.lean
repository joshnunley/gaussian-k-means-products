import FiveTaylor
import PursuitMerge
import PursuitCooled
/-! The gained variance of a step path. It is a sum over the steps of the mass times the increase of
the agreement of the function on two correlated Gaussian vectors. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {δ : ℝ} {f : Ev r → ℝ}

/-- The mean of the product of the values of `f` at two standard Gaussian vectors with common part of
covariance `R`, written with the conditional mean given the common part. -/
def agree (f : Ev r → ℝ) (R : Mt r) : ℝ := ∫ g, (∫ g', f (g + g') ∂gau (1 - R)) ^ 2 ∂gau R

/-- Masses and increments of a path as steps. -/
def lawsteps (l : List (ℝ × Mt r)) : List (ℝ × Measure (Ev r)) := l.map fun s => (s.1, gau s.2)

/-- The total increase of `c` along the increments, weighted by the masses. -/
def climbs (c : Mt r → ℝ) : Mt r → List (ℝ × Mt r) → ℝ
  | _, [] => 0
  | R, s :: l => s.1 * (c (R + s.2) - c R) + climbs c (R + s.2) l

theorem lawsteps_good {l : List (ℝ × Mt r)} (h : ∀ s ∈ l, 0 ≤ s.1) : Good (lawsteps l) := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact ⟨h t ht, inferInstance⟩

/-- Two Gaussian shifts in a row are one. -/
theorem shift_twice (h : Within δ f) {a b : Mt r} (ha : a.PosSemidef) (hb : b.PosSemidef) (x : Ev r) :
    ∫ g, ∫ g', f (x + g + g') ∂gau b ∂gau a = ∫ g, f (x + g) ∂gau (a + b) := by
  have e := lm_conv (m := 0) (γ₁ := gau a) (γ₂ := gau b) (h.shift x).bdd
  simp only [lm, if_true, gau_conv ha hb, ← add_assoc] at e
  exact e

theorem flat_steps (h : Within δ f) : ∀ {l : List (ℝ × Mt r)} (_ : ∀ s ∈ l, s.2.PosSemidef) (x : Ev r),
    flat (lawsteps l) f x = ∫ g, f (x + g) ∂gau (l.map Prod.snd).sum
  | [], _, x => by simp [lawsteps, flat, gau_zero]
  | s :: l, hl, x => by
    have hl' : ∀ t ∈ l, t.2.PosSemidef := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have ps : (l.map Prod.snd).sum.PosSemidef := by
      clear hl
      induction l with
      | nil => simpa using PosSemidef.zero
      | cons t l ih =>
        rw [List.map_cons, List.sum_cons]
        exact (hl' t List.mem_cons_self).add (ih fun u hu => hl' u (List.mem_cons_of_mem _ hu))
    rw [List.map_cons, List.sum_cons, ← shift_twice h (hl s List.mem_cons_self) ps]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    exact flat_steps h hl' (x + g)

theorem sum_psd : ∀ {l : List (ℝ × Mt r)} (_ : ∀ s ∈ l, s.2.PosSemidef), (l.map Prod.snd).sum.PosSemidef
  | [], _ => by simpa using PosSemidef.zero
  | s :: l, hl => by
    rw [List.map_cons, List.sum_cons]
    exact (hl s List.mem_cons_self).add (sum_psd fun t ht => hl t (List.mem_cons_of_mem _ ht))

/-- **The gained variance.** -/
theorem gained_climbs (h : Within δ f) : ∀ {l : List (ℝ × Mt r)} (_ : ∀ s ∈ l, s.2.PosSemidef) (_ : ∀ s ∈ l, 0 ≤ s.1) (_ : ∀ s ∈ l, s.1 ≤ 1) {R : Mt r} (_ : R.PosSemidef) (_ : R + (l.map Prod.snd).sum = 1),
    ∫ g, gained (lawsteps l) f g ∂gau R = climbs (agree f) R l
  | [], _, _, _, _, _, _ => by simp [lawsteps, gained, climbs]
  | s :: l, hl, h0, h1, R, hR, e => by
    have hs := hl s List.mem_cons_self
    have hl' : ∀ t ∈ l, t.2.PosSemidef := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have h0' : ∀ t ∈ l, 0 ≤ t.1 := fun t ht => h0 t (List.mem_cons_of_mem _ ht)
    have h1' : ∀ t ∈ l, t.1 ≤ 1 := fun t ht => h1 t (List.mem_cons_of_mem _ ht)
    have ps := sum_psd hl'
    rw [List.map_cons, List.sum_cons, ← add_assoc] at e
    have ih := gained_climbs h hl' h0' h1' (hR.add hs) e
    have g := lawsteps_good h0'
    have g1 : ∀ t ∈ lawsteps l, t.1 ≤ 1 := by
      intro t ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht; exact h1' u hu
    have wg := gained_within h g g1
    have wf := flat_within h g
    have e1 : 1 - (R + s.2) = (l.map Prod.snd).sum := by rw [← e]; abel
    have e2 : 1 - R = s.2 + (l.map Prod.snd).sum := by rw [← e]; abel
    -- the two agreements
    have a1 : agree f (R + s.2) = ∫ x, ∫ g, flat (lawsteps l) f (x + g) ^ 2 ∂gau s.2 ∂gau R := by
      have := shift_twice wf.sq hR hs 0
      simp only [zero_add] at this
      rw [this, agree, e1]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only [flat_steps h hl'])
    have a2 : agree f R = ∫ x, (∫ g, flat (lawsteps l) f (x + g) ∂gau s.2) ^ 2 ∂gau R := by
      rw [agree, e2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [← shift_twice h hs ps]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun g => (flat_steps h hl' (x + g)).symm)
    have i1 := (wg.avg (gau s.2)).int (gau R)
    have i2 := (wf.sq.avg (gau s.2)).int (gau R)
    have i3 := (wf.avg (gau s.2)).sq.int (gau R)
    have b := shift_twice wg hR hs 0
    simp only [zero_add] at b
    change ∫ x, ((∫ g, gained (lawsteps l) f (x + g) ∂gau s.2) + s.1 * ((∫ g, flat (lawsteps l) f (x + g) ^ 2 ∂gau s.2) - (∫ g, flat (lawsteps l) f (x + g) ∂gau s.2) ^ 2)) ∂gau R = _
    have i4 : Integrable (fun x => (∫ g, flat (lawsteps l) f (x + g) ^ 2 ∂gau s.2) - (∫ g, flat (lawsteps l) f (x + g) ∂gau s.2) ^ 2) (gau R) := i2.sub i3
    have i5 : Integrable (fun x => s.1 * ((∫ g, flat (lawsteps l) f (x + g) ^ 2 ∂gau s.2) - (∫ g, flat (lawsteps l) f (x + g) ∂gau s.2) ^ 2)) (gau R) := i4.const_mul _
    rw [integral_add i1 i5, integral_const_mul, integral_sub i2 i3, b, ih, ← a1, ← a2, climbs]
    ring

/-- Masses and increments of a step path, with the last step. -/
def moves (p : Path r) : List (ℝ × Mt r) := List.ofFn (fun j => (p.s j, p.inc j)) ++ [(1, 1 - p.q (Fin.last p.l))]

theorem moves_steps (p : Path r) : lawsteps (moves p) = p.steps := by
  rw [lawsteps, moves, List.map_append, List.map_ofFn]; rfl

theorem moves_psd (p : Path r) : ∀ s ∈ moves p, s.2.PosSemidef := by
  intro s hs
  rw [moves, List.mem_append, List.mem_ofFn, List.mem_singleton] at hs
  rcases hs with ⟨j, rfl⟩ | rfl
  · exact p.inc_psd j
  · exact p.last.posSemidef

theorem moves_mass (p : Path r) : ∀ s ∈ moves p, 0 ≤ s.1 ∧ s.1 ≤ 1 := by
  intro s hs
  rw [moves, List.mem_append, List.mem_ofFn, List.mem_singleton] at hs
  rcases hs with ⟨j, rfl⟩ | rfl
  · exact ⟨p.start ▸ p.increasing.monotone (Fin.zero_le j), (p.below j).le⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem moves_sum (p : Path r) : ((moves p).map Prod.snd).sum = 1 := by
  rw [moves, List.map_append, List.map_ofFn, List.sum_append, List.sum_ofFn]
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [p.sum_inc]; abel

theorem moves_length (p : Path r) : (moves p).length = p.l + 2 := by simp [moves]

/-- The gain of a function along a step path. -/
def gain (c : Mt r → ℝ) (p : Path r) : ℝ := climbs c 0 (moves p)

/-- **The recursion at a small function.** -/
theorem path_small (hδ : δ ≤ 1 / 8) (h : Within δ f) {L B : ℝ} (hf : Tame L B f) (p : Path r) :
    |chain p.steps f 0 - ((∫ g, f g ∂gau (1 : Mt r)) + gain (agree f) p / 2)| ≤ (p.l + 2) * (8 * δ ^ 3) := by
  have t := chain_small hδ h hf (l := p.steps) p.steps_good p.steps_le 0
  have e1 : flat p.steps f 0 = ∫ g, f g ∂gau (1 : Mt r) := by
    rw [← moves_steps, flat_steps h (moves_psd p), moves_sum]; simp only [zero_add]
  have e2 : gained p.steps f 0 = gain (agree f) p := by
    have := gained_climbs h (moves_psd p) (fun s hs => (moves_mass p s hs).1) (fun s hs => (moves_mass p s hs).2) PosSemidef.zero (by rw [zero_add, moves_sum])
    rw [gau_zero, moves_steps, integral_dirac] at this
    exact this
  have e3 : (p.steps.length : ℝ) = p.l + 2 := by
    rw [← moves_steps, lawsteps, List.length_map, moves_length]; push_cast; ring
  rwa [e1, e2, e3] at t
end GaussianCenters
#print axioms GaussianCenters.path_small
