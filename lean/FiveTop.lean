import FiveUncap
/-! **The winner function** of a simplex, and its limit functional. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {f : Ev r → ℝ} {L : ℝ}

theorem cut_sym (sf : Sym e f) (T m : ℝ) : Sym e fun x => cut T f x - m := fun O π h x => by simp only [cut, sf O π h x]

theorem center_cap (h : Lip L f) : ∃ M, Cap (center f) M := by
  have m := h.mild
  refine ⟨∫ x, (f x - mean f) ^ 2 ∂gau (1 : Mt r), fun R h0 h1 => ?_⟩
  have a : Mild (|f 0| + |L| + |mean f|) fun x => f x - mean f := ⟨m.meas.sub_const _, fun x => by
    have n := norm_nonneg x
    refine (abs_sub _ _).trans ((add_le_add (m.le x) (le_mul_of_one_le_right (abs_nonneg (mean f)) (by linarith : 1 ≤ 1 + ‖x‖))).trans_eq (by ring))⟩
  have p : 0 ≤ center f R := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg p]
  exact avg_sq a h0 h1

/-- **Scalar paths are enough for Lipschitz functions.** -/
theorem lip_flat [Nonempty (Fin r)] (he : Simplex r e) (h : Lip L f) (sf : Sym e f) {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ p : Path r, Flat p ∧ p.A + gain (fun R => β ^ 2 * center f R) p / 2 ≤ cold (fun R => β ^ 2 * center f R) + τ := by
  obtain ⟨M, cap⟩ := center_cap h
  obtain ⟨T, T0, hT⟩ := cut_near h (show 0 < τ / (4 * β ^ 2) by positivity)
  have t := cut_tame h T0
  set g : Ev r → ℝ := fun x => β * (cut T f x - mean (cut T f)) with hg
  have m0 : ∫ x, (cut T f x - mean (cut T f)) ∂gau (1 : Mt r) = 0 := by
    rw [integral_sub ((cut_mild h T0).int _) (integrable_const _)]; simp [mean]
  have t2 : Tame L (T + |mean (cut T f)|) fun x => cut T f x - mean (cut T f) :=
    ⟨fun x y => by have := t.lip x y; linarith, fun x => (abs_sub _ _).trans (add_le_add (t.bdd x) le_rfl)⟩
  have fg : Fine g := Fine.smul ⟨⟨_, _, t2⟩, m0⟩ β
  have sg : Sym e g := fun O π hO x => by simp only [hg, cut, sf O π hO x]
  have ag : agree g = fun R => β ^ 2 * center (cut T f) R := funext fun R => agree_smul _ _ R
  obtain ⟨p, hp, hA⟩ := flat_enough he fg sg (show 0 < τ / 4 by positivity)
  rw [ag] at hA
  have b0 : β ^ 2 ≠ 0 := by positivity
  have c1 : Cap (fun R => β ^ 2 * center f R - β ^ 2 * center (cut T f) R) (τ / 4) := fun R h0 h1 => by
    simp only [← mul_sub]
    rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hT R h0 h1) (by positivity)).trans_eq ?_
    field_simp
  obtain ⟨M', cap'⟩ : ∃ M', Cap (center (cut T f)) M' := center_cap (L := L) t.lip
  have near := cold_near (cap.scale (β ^ 2)) (cap'.scale (β ^ 2)) c1
  have g1 : gain (fun R => β ^ 2 * center f R) p = gain (fun R => β ^ 2 * center f R - β ^ 2 * center (cut T f) R) p + gain (fun R => β ^ 2 * center (cut T f) R) p := by
    rw [← gain_add]; congr 1; funext R; ring
  have g2 := (abs_le.mp (c1.gain p)).2
  have g3 := (abs_le.mp near).1
  exact ⟨p, hp, by linarith⟩

/-- **The integral formula for a Lipschitz function** whose agreement is a power series on scalars. -/
theorem lip_width [Nonempty (Fin r)] (he : Simplex r e) (h : Lip L f) (sf : Sym e f) {c : ℕ → ℝ} (hc : Curve c) (hG : ∀ s ∈ Icc (0:ℝ) 1, center f (s • 1) = ser c s) :
    Tendsto (fun β : ℝ => cold (fun R => β ^ 2 * center f R) / β) atTop (𝓝 (√r * width c)) := by
  obtain ⟨M, cap⟩ := center_cap h
  exact cold_width hc he.pos (k := 0) (fun s hs => by rw [hG s hs, add_zero]) cap fun β hβ τ hτ => lip_flat he h sf hβ hτ

/-! ### The largest product with a vertex -/

/-- The largest product with a vertex of the simplex. -/
def top (e : Fin (r + 1) → Ev r) (x : Ev r) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => ⟪e i, x⟫

theorem le_top (e : Fin (r + 1) → Ev r) (x : Ev r) (i) : ⟪e i, x⟫ ≤ top e x := Finset.le_sup' (fun i => ⟪e i, x⟫) (Finset.mem_univ i)
theorem top_le {x : Ev r} {c : ℝ} (h : ∀ i, ⟪e i, x⟫ ≤ c) : top e x ≤ c := Finset.sup'_le _ _ fun i _ => h i
theorem exists_top (e : Fin (r + 1) → Ev r) (x : Ev r) : ∃ i, top e x = ⟪e i, x⟫ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ⟪e i, x⟫
  exact ⟨i, hi⟩

theorem top_lip (he : Simplex r e) : Lip 1 (top e) := fun x y => top_le fun i => by
  have a := le_top e y i
  have b := real_inner_le_norm (e i) (x - y)
  rw [he.norm, inner_sub_right] at b
  linarith

theorem top_sym : Sym e (top e) := fun O π h x => by
  have back (i) : O.symm (e (π i)) = e i := by rw [LinearIsometryEquiv.symm_apply_eq, h]
  have k (i) : ⟪e (π i), O x⟫ = ⟪e i, x⟫ := by rw [← h, O.inner_map_map]
  refine le_antisymm (top_le fun i => ?_) (top_le fun i => ?_)
  · have := k (π.symm i); rw [Equiv.apply_symm_apply] at this; rw [this]; exact le_top e x _
  · rw [← k]; exact le_top e _ _
end GaussianCenters
#print axioms GaussianCenters.lip_width
