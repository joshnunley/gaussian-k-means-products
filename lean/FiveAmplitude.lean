import FiveCold
import PursuitMarkedFormula
import PursuitTheoremOne
import PursuitFrameExist
import PursuitApproach
/-! **Convexity in the size of a potential.** The log normalizer is convex in the size of a part of the
potential. So the limit functional is convex in the size and concave in the square of the size.
Hence it is nearly linear, and all nearly optimal paths have nearly the same gain. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (onScores infimum rowterm logpart)
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

section free
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

theorem scores_bdd {f : (Fin r → ℝ) → ℝ} {L B : ℝ} (h : Tame L B fun v : Ev r => f v.ofLp) {d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] (x : Fin d → ℝ) :
    Bdd fun U : Matrix (Fin d) (Fin r) ℝ => f (Uᵀ *ᵥ x) := by
  have c : Continuous f := h.continuous.comp (PiLp.continuous_toLp 2 _)
  have e : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => Uᵀ *ᵥ x := continuous_id.matrix_transpose.matrix_mulVec continuous_const
  exact ⟨(c.comp e).measurable, B, fun U => h.bdd (toLp 2 (Uᵀ *ᵥ x))⟩

theorem bdd_sum {T ι : Type*} [MeasurableSpace T] (I : Finset ι) {f : ι → T → ℝ} (h : ∀ i, Bdd (f i)) : Bdd fun t => ∑ i ∈ I, f i t := by
  choose m B hB using h
  exact ⟨Finset.measurable_fun_sum I fun i _ => m i, ∑ i ∈ I, B i, fun t => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hB i t)⟩

/-- The log normalizer is convex in the potential. -/
theorem logpart_convex {F G : Y → (Fin r → ℝ) → ℝ} {L B L' B' : ℝ} (hF : ∀ y, Tame L B (onScores F y)) (hG : ∀ y, Tame L' B' (onScores G y)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {n d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] (σ : Measure (Matrix (Fin d) (Fin r) ℝ)) [IsProbabilityMeasure σ] (y : Fin n → Y) (X : Fin n → Fin d → ℝ) :
    logpart σ (fun y x => a * F y x + b * G y x) y X ≤ a * logpart σ F y X + b * logpart σ G y X := by
  have h1 := bdd_sum Finset.univ fun i => scores_bdd (hF (y i)) (X i)
  have h2 := bdd_sum Finset.univ fun i => scores_bdd (hG (y i)) (X i)
  have := lm_convex (σ := σ) one_pos h1 h2 ha hb hab
  simp only [lm, one_ne_zero, if_false, inv_one, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib] at this
  exact this

theorem tame_add {f g : Ev r → ℝ} {L B L' B' : ℝ} (hf : Tame L B f) (hg : Tame L' B' g) : Tame (L + L') (B + B') fun x => f x + g x where
  lip x z := by have := hf.lip x z; have := hg.lip x z; linarith
  bdd x := (abs_add_le _ _).trans (add_le_add (hf.bdd x) (hg.bdd x))

/-- One size of the system. -/
theorem mean_convex {F G : Y → (Fin r → ℝ) → ℝ} {L B L' B' : ℝ} (mF : Measurable (Function.uncurry F)) (mG : Measurable (Function.uncurry G)) (hF : ∀ y, Tame L B (onScores F y)) (hG : ∀ y, Tame L' B' (onScores G y))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (mS : Measurable (Function.uncurry fun y x => a * F y x + b * G y x)) (hS : ∀ y, Tame (a * L + b * L') (a * B + b * B') (onScores (fun y x => a * F y x + b * G y x) y))
    (n : ℕ) {d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] (iσ : Projection.Rotation.Invariant σ) :
    ∫ z, logpart σ (fun y x => a * F y x + b * G y x) z.1 z.2 ∂(Measure.pi fun _ : Fin n => ν).prod (gaussMatrix n d) ≤
      a * ∫ z, logpart σ F z.1 z.2 ∂(Measure.pi fun _ : Fin n => ν).prod (gaussMatrix n d) + b * ∫ z, logpart σ G z.1 z.2 ∂(Measure.pi fun _ : Fin n => ν).prod (gaussMatrix n d) := by
  obtain ⟨ρ, pρ, eρ⟩ := Projection.Gibbs.exists_state iσ
  have iF := (Projection.Gibbs.logpart_dist (ν := ν) (ρ := ρ) (n := n) mF fun y x => (hF y).bdd (toLp 2 x)).1
  have iG := (Projection.Gibbs.logpart_dist (ν := ν) (ρ := ρ) (n := n) mG fun y x => (hG y).bdd (toLp 2 x)).1
  have iS := (Projection.Gibbs.logpart_dist (ν := ν) (ρ := ρ) (n := n) mS fun y x => (hS y).bdd (toLp 2 x)).1
  rw [eρ] at iF iG iS
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iF.const_mul a) (iG.const_mul b)]
  exact integral_mono iS ((iF.const_mul a).add (iG.const_mul b)) fun z => logpart_convex hF hG ha hb hab σ z.1 z.2

theorem infimum_convex_aux [Nonempty (Fin r)] [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)] {F G : Y → (Fin r → ℝ) → ℝ} {L B L' B' : ℝ} (mF : Measurable (Function.uncurry F)) (mG : Measurable (Function.uncurry G)) (hF : ∀ y, Tame L B (onScores F y)) (hG : ∀ y, Tame L' B' (onScores G y))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {α : ℝ} (α0 : 0 ≤ α) :
    infimum (fun y x => a * F y x + b * G y x) ν α ≤ a * infimum F ν α + b * infimum G ν α := by
  choose σ pσ iσ using fun N : ℕ => Projection.Rotation.exists_invariant (r := r) (d := r + N) (Nat.le_add_right r N)
  have hd : Tendsto (fun k => r + k) atTop atTop := tendsto_atTop_mono (fun k => Nat.le_add_left k r) tendsto_id
  have hn : Tendsto (fun k : ℕ => ((⌊α * ((r + k : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((r + k : ℕ) : ℝ)) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop α0).comp (tendsto_natCast_atTop_atTop.comp hd)
  have hS (y : Y) : Tame (a * L + b * L') (a * B + b * B') (onScores (fun y x => a * F y x + b * G y x) y) := tame_add (tame_scale (hF y) ha) (tame_scale (hG y) hb)
  have mS : Measurable (Function.uncurry fun y x => a * F y x + b * G y x) := (mF.const_mul a).add (mG.const_mul b)
  have t1 := Projection.Gibbs.pressure_mean (ν := ν) (σ := σ) mF hF hd hn iσ
  have t2 := Projection.Gibbs.pressure_mean (ν := ν) (σ := σ) mG hG hd hn iσ
  have t3 := Projection.Gibbs.pressure_mean (ν := ν) (σ := σ) mS hS hd hn iσ
  refine le_of_tendsto_of_tendsto t3 ((t1.const_mul a).add (t2.const_mul b)) (Eventually.of_forall fun k => ?_)
  have m := mean_convex (ν := ν) mF mG hF hG ha hb hab mS hS ⌊α * ((r + k : ℕ) : ℝ)⌋₊ (iσ k)
  have := div_le_div_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) (r + k))
  simp only
  refine this.trans_eq (by ring)

/-- **The pressure formula is convex in the potential.** -/
theorem infimum_convex [Nonempty (Fin r)] {F G : Y → (Fin r → ℝ) → ℝ} {L B L' B' : ℝ} (mF : Measurable (Function.uncurry F)) (mG : Measurable (Function.uncurry G)) (hF : ∀ y, Tame L B (onScores F y)) (hG : ∀ y, Tame L' B' (onScores G y))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {α : ℝ} (α0 : 0 ≤ α) :
    infimum (fun y x => a * F y x + b * G y x) ν α ≤ a * infimum F ν α + b * infimum G ν α :=
  have m : ∀ N : ℕ, ∃ i : MeasurableSpace (Matrix (Fin N) (Fin r) ℝ), @BorelSpace _ _ i := fun _ => ⟨borel _, @BorelSpace.mk _ _ (borel _) rfl⟩
  let i := fun N => (m N).choose
  have _j : ∀ N, @BorelSpace (Matrix (Fin N) (Fin r) ℝ) _ (i N) := fun N => (m N).choose_spec
  infimum_convex_aux mF mG hF hG ha hb hab α0
end free

/-! ### Two sizes -/
section two
variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ} {L B L' B' : ℝ}

/-- The agreement for finitely many marks. -/
theorem total_sum (F : Y → (Fin r → ℝ) → ℝ) (R : Mt r) : total F ν R = ∑ y, ν.real {y} * agree (onScores F y) R := by
  rw [total, integral_fintype Integrable.of_finite]; rfl

theorem family_meas (hF : ∀ y, Tame L B (onScores F y)) : Measurable (Function.uncurry F) :=
  measurable_from_prod_countable_right fun y => (hF y).continuous.measurable.comp (PiLp.continuous_toLp 2 _).measurable

theorem tame_scale' {f : Ev r → ℝ} (h : Tame L B f) (a : ℝ) : Tame (|a| * L) (|a| * B) fun x => a * f x where
  lip x y := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha]; have := mul_le_mul_of_nonneg_left (h.lip x y) ha; linarith
    · rw [abs_of_nonpos ha]; have := mul_le_mul_of_nonneg_left (h.lip y x) (neg_nonneg.mpr ha); rw [norm_sub_rev] at this; linarith
  bdd x := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bdd x) (abs_nonneg a)

/-- **The limit functional is convex in the potential.** -/
theorem cold_convex [Nonempty (Fin r)] (hF : ∀ y, Tame L B (onScores F y)) (hG : ∀ y, Tame L' B' (onScores G y)) (cF : ∀ y, ∫ g, onScores F y g ∂gau (1 : Mt r) = 0) (cG : ∀ y, ∫ g, onScores G y g ∂gau (1 : Mt r) = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    cold (total (fun y x => a * F y x + b * G y x) ν) ≤ a * cold (total F ν) + b * cold (total G ν) := by
  have hS (y : Y) : Tame (|a| * L + |b| * L') (|a| * B + |b| * B') (onScores (fun y x => a * F y x + b * G y x) y) := tame_add (tame_scale' (hF y) a) (tame_scale' (hG y) b)
  have cS (y : Y) : ∫ g, onScores (fun y x => a * F y x + b * G y x) y g ∂gau (1 : Mt r) = 0 := by
    change ∫ g, (a * onScores F y g + b * onScores G y g) ∂gau (1 : Mt r) = 0
    rw [integral_add ((bdd_int (hF y).continuous.measurable (hF y).bdd).const_mul a) ((bdd_int (hG y).continuous.measurable (hG y).bdd).const_mul b), integral_const_mul, integral_const_mul, cF, cG]; ring
  refine le_of_tendsto_of_tendsto (cold_limit (ν := ν) (family_meas hS) hS cS) (((cold_limit (ν := ν) (family_meas hF) hF cF).const_mul a).add ((cold_limit (ν := ν) (family_meas hG) hG cG).const_mul b)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with α α0
  have tF (y : Y) := tame_scale' (hF y) (√α)⁻¹
  have tG (y : Y) := tame_scale' (hG y) (√α)⁻¹
  have e : (fun y x => (√α)⁻¹ * (a * F y x + b * G y x)) = fun y x => a * ((√α)⁻¹ * F y x) + b * ((√α)⁻¹ * G y x) := by funext y x; ring
  rw [e]
  exact infimum_convex (family_meas (F := fun y x => (√α)⁻¹ * F y x) tF) (family_meas (F := fun y x => (√α)⁻¹ * G y x) tG) tF tG ha hb hab α0
end two
end GaussianCenters
#print axioms GaussianCenters.cold_convex
