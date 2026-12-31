import FiveColumns
import FiveQuartet
import FiveLarge
import FiveBounds
/-! **Theorem 1** in the quantities of the paper, with `k = r + 1` centers. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r n d : ℕ} {e : Fin (r + 1) → Ev r}

/-- The number `a = E max Z_i / √γ` for `k = r + 1` independent standard normal variables and `γ = r / k`. -/
def radius (r : ℕ) : ℝ := (∫ z, Finset.univ.sup' Finset.univ_nonempty z ∂gauss (Fin (r + 1))) / √((r:ℝ) / (r + 1))

theorem radius_eq (h : Simplex r e) : mean (top e) = radius r := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  set g := √((r:ℝ) / (r + 1)) with hg
  have g0 : 0 < g := Real.sqrt_pos.mpr (by positivity)
  have g2 : g ^ 2 = (r:ℝ) / (r + 1) := Real.sq_sqrt (by positivity)
  have c : g * ((r + 1 : ℝ) / r) = g⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_right_comm, ← sq, g2]; field_simp
  have t (x : Fin (r + 1) → ℝ) : top e (drop e (toLp 2 x)) = g⁻¹ * Finset.univ.sup' Finset.univ_nonempty x - g * (1 / r) * ∑ i, x i := by
    unfold top
    simp only [drop_score h, ← hg, c]
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun j _ => sub_le_sub_right (mul_le_mul_of_nonneg_left (Finset.le_sup' x (Finset.mem_univ j)) (inv_pos.mpr g0).le) _
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      rw [hj]
      exact Finset.le_sup' (fun j => g⁻¹ * x j - g * (1 / r) * ∑ i, x i) (Finset.mem_univ j)
  have i1 (i : Fin (r + 1)) : Integrable (fun x : Fin (r + 1) → ℝ => x i) (gauss (Fin (r + 1))) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
    exact integrable_comp_eval (μ := fun _ : Fin (r + 1) => gaussianReal 0 1) (i := i) (f := fun x => x) this
  have z (i : Fin (r + 1)) : ∫ x : Fin (r + 1) → ℝ, x i ∂gauss (Fin (r + 1)) = 0 := by
    have := integral_comp_eval (μ := fun _ : Fin (r + 1) => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x) aestronglyMeasurable_id
    exact this.trans integral_id_gaussianReal
  have m : Measurable fun x : Fin (r + 1) → ℝ => Finset.univ.sup' Finset.univ_nonempty x := by
    have : (fun x : Fin (r + 1) → ℝ => Finset.univ.sup' Finset.univ_nonempty x) = Finset.univ.sup' Finset.univ_nonempty fun j (x : Fin (r + 1) → ℝ) => x j := by
      funext x; rw [Finset.sup'_apply]
    rw [this]; exact Finset.measurable_sup' _ fun j _ => measurable_pi_apply j
  have i2 : Integrable (fun x : Fin (r + 1) → ℝ => Finset.univ.sup' Finset.univ_nonempty x) (gauss (Fin (r + 1))) := by
    refine (integrable_finsetSum Finset.univ fun i _ => (i1 i).abs).mono' m.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    rw [hj]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have mt : Measurable (top e) := (top_lip h).cont.measurable
  have dr := gau_drop h zero_le_one
  rw [one_smul, one_smul] at dr
  rw [mean, ← dr, integral_map drop_cont.measurable.aemeasurable mt.aestronglyMeasurable]
  have b := gau_gauss (f := fun x : Fin (r + 1) → ℝ => top e (drop e (toLp 2 x))) (mt.comp (drop_cont.measurable.comp (PiLp.continuous_toLp 2 _).measurable))
  refine Eq.trans ?_ (b.trans ?_)
  · rfl
  · simp only [t]
    rw [integral_sub (i2.const_mul _) ((integrable_finsetSum _ fun i _ => i1 i).const_mul _), integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => i1 i]
    simp only [z, Finset.sum_const_zero, mul_zero, sub_zero]
    rw [radius, ← hg, div_eq_inv_mul]

/-- **The score** `S(A) = (J_n(A) - a² / 2) / (a u)` of a tuple of `k = r + 1` sites, where `J_n(A) = n⁻¹ ∑ max_j (X_i · a_j - ‖a_j‖² / 2)` and `u = √(d / n)`. -/
def S (X : Fin n → Fin d → ℝ) (A : Fin (r + 1) → Ev d) : ℝ :=
  ((n:ℝ)⁻¹ * ∑ l, Finset.univ.sup' Finset.univ_nonempty (fun j => X l ⬝ᵥ (A j).ofLp - ‖A j‖ ^ 2 / 2) - radius r ^ 2 / 2) / (radius r * √((d:ℝ) / n))

theorem S_eq (h : Simplex r e) (X : Fin n → Fin d → ℝ) (A : Fin (r + 1) → Ev d) : sitescore e X A = S X A := by
  rw [sitescore, radius_eq h]; rfl

/-- **Attainment of the leading optimum**: `sup_A S(A) - S(A_out) → 0` in probability, where `A_out` is the output of the procedure after the allowed number of products. -/
def Attain (r : ℕ) {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) (n d T : ℕ → ℕ) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))) : Prop :=
  ∀ ε > (0:ℝ), Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | ε ≤ |(⨆ A : Fin (r + 1) → Ev (d k), S p.2 A) - S p.2 ((P k).result (T k) p.1 p.2)|}) atTop (𝓝 0)

/-- There is a randomized procedure with at most `T` products that attains the leading optimum. -/
def Possible (r : ℕ) (n d T : ℕ → ℕ) : Prop :=
  ∃ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (ρ : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (ρ k)) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Attain r ρ n d T P

theorem attain_eq (h : Simplex r e) {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) (n d T : ℕ → ℕ) (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))) :
    Attain r ρ n d T P ↔ Attains e ρ n d T P := by
  simp only [Attain, Attains, topscore, S_eq h]

/-- The constant `M_k = √r · P(χ)` does not depend on the coordinates of the simplex. -/
theorem crown_limit (h : Simplex r e) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => datalaw (n k) (d k) {X | ε ≤ |(⨆ A : Fin (r + 1) → Ev (d k), S X A) - crown e|}) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal_zero_iff (fun k => measure_ne_top _ _)).mp (full_limit h hd hn hε)
  simpa only [topscore, S_eq h] using this

/-- **Theorem 1 (Product threshold)**, for `k = r + 1` centers. The dimension and the sample size per dimension both diverge. There is a constant `M` in `[a, √r]`, equal to `√r · P(χ)`,
such that the largest score converges to `M` in probability. For `k ≤ 4` attainment is possible if and only if the number of products diverges.
For `k ≥ 5` every procedure with at most `δ d` products stays below `M - η` with probability tending to one. Hence attainment needs more than `δ d` products eventually, and `d` products suffice. -/
theorem product_threshold (hr : 0 < r) : ∃ M : ℝ, radius r ≤ M ∧ M ≤ √r ∧ (∀ e : Fin (r + 1) → Ev r, Simplex r e → M = √r * width (chi e)) ∧
    (∀ {n d : ℕ → ℕ}, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → ∀ ε > (0:ℝ),
      Tendsto (fun k => datalaw (n k) (d k) {X | ε ≤ |(⨆ A : Fin (r + 1) → Ev (d k), S X A) - M|}) atTop (𝓝 0)) ∧
    (r + 1 ≤ 4 → ∀ {n d T : ℕ → ℕ}, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → (Possible r n d T ↔ Tendsto T atTop atTop)) ∧
    (5 ≤ r + 1 → ∃ δ > (0:ℝ), ∃ η > (0:ℝ),
      (∀ {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ} (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))),
        Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → (∀ᶠ k in atTop, (T k : ℝ) ≤ δ * d k) →
        Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | M - η ≤ S p.2 ((P k).result (T k) p.1 p.2)}) atTop (𝓝 0)) ∧
      (∀ {n d T : ℕ → ℕ}, Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → Possible r n d T → ∀ᶠ k in atTop, δ * d k < T k)) ∧
    (∀ {n d T : ℕ → ℕ}, (∀ᶠ k in atTop, d k ≤ T k) → Possible r n d T) := by
  obtain ⟨e, h⟩ := exists_simplex hr
  refine ⟨crown e, radius_eq h ▸ crown_ge h, crown_le h, fun e' h' => ?_, fun hd hn ε hε => crown_limit h hd hn hε, fun hk n d T hd hn => ?_, fun hk => ?_, fun {n d T} hT => ?_⟩
  · -- both constants are the limit of the same score
    change crown e = crown e'
    by_contra ne
    have q : 0 < |crown e - crown e'| / 2 := by have := abs_pos.mpr (sub_ne_zero.mpr ne); positivity
    have hd : Tendsto (fun k : ℕ => k + 1) atTop atTop := tendsto_add_atTop_nat 1
    have hn : Tendsto (fun k : ℕ => (((k + 1) ^ 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop atTop := by
      refine (tendsto_natCast_atTop_atTop.comp hd).congr fun k => ?_
      simp only [Function.comp_apply]; push_cast; field_simp
    have t := (crown_limit h hd hn q).add (crown_limit h' hd hn q)
    rw [add_zero] at t
    obtain ⟨k, hk⟩ := (t.eventually_lt_const one_pos).exists
    refine absurd hk (not_lt.mpr ?_)
    rw [← measure_univ (μ := datalaw ((k + 1) ^ 2) (k + 1))]
    refine (measure_mono fun X _ => ?_).trans (measure_union_le _ _)
    by_contra out
    rw [mem_union, not_or] at out
    have a : |(⨆ A : Fin (r + 1) → Ev (k + 1), S X A) - crown e| < |crown e - crown e'| / 2 := not_le.mp out.1
    have b : |(⨆ A : Fin (r + 1) → Ev (k + 1), S X A) - crown e'| < |crown e - crown e'| / 2 := not_le.mp out.2
    have d := abs_sub_le (crown e) (⨆ A : Fin (r + 1) → Ev (k + 1), S X A) (crown e')
    rw [abs_sub_comm (crown e) (⨆ A : Fin (r + 1) → Ev (k + 1), S X A)] at d
    linarith
  · have a := attains_iff h (recipe_small h (by omega)) (T := T) hd hn
    simpa only [Possible, attain_eq h] using a
  · obtain ⟨δ, hδ, η, hη, c⟩ := five_costly h (by omega)
    refine ⟨δ, hδ, η, hη, fun ρ _ _ _ _ P hd hn hT => ?_, fun {n d T} hd hn ⟨Ω, _, ρ, _, P, at'⟩ => ?_⟩
    · simpa only [S_eq h] using c ρ P hd hn hT
    · rw [attain_eq h] at at'
      by_contra q
      rw [not_eventually] at q
      obtain ⟨φ, mono, hφ⟩ := extraction_of_frequently_atTop q
      have t := mono.tendsto_atTop
      exact gap_fails h (fun k => ρ (φ k)) (fun k => P (φ k)) (hd.comp t) (hn.comp t) hη
        (c (fun k => ρ (φ k)) (n := fun k => n (φ k)) (d := fun k => d (φ k)) (T := fun k => T (φ k)) (fun k => P (φ k)) (hd.comp t) (hn.comp t) (Eventually.of_forall fun k => not_lt.mp (hφ k)))
        fun ε hε => (at' ε hε).comp t
  · simpa only [Possible, attain_eq h] using columns_attain h hT
end GaussianCenters
#print axioms GaussianCenters.product_threshold
#print axioms GaussianCenters.crown_limit
#print axioms GaussianCenters.radius_eq
