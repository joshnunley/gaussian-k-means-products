import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! Two small rows against one larger row. For centered bounded row potentials the mean log
normalizer depends on the sizes of the rows only through the sum of their squares, up to a third
order error for each exchanged pair. -/
open MeasureTheory Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

/-- The mean of a bounded function is bounded. -/
theorem mean_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ} (h : ∀ x, |f x| ≤ C) : |∫ x, f x ∂P| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := P) (f := f) (C := C) (Eventually.of_forall h)
  simpa using this

/-- A bounded measurable function is integrable. -/
theorem bdd_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (m : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f P :=
  Integrable.of_bound m.aestronglyMeasurable C (Eventually.of_forall h)

section taylor
variable {U : Type*} [MeasurableSpace U] {P : Measure U} [IsProbabilityMeasure P]

/-- Second order expansion of the logarithm of an exponential mean. -/
theorem log_taylor {g : U → ℝ} (mg : Measurable g) {δ : ℝ} (hg : ∀ u, |g u| ≤ δ) (hδ : δ ≤ 1 / 4) :
    |Real.log (∫ u, Real.exp (g u) ∂P) - ∫ u, g u ∂P - ((∫ u, g u ^ 2 ∂P) - (∫ u, g u ∂P) ^ 2) / 2| ≤ 4 * δ ^ 3 := by
  obtain ⟨u₀⟩ : Nonempty U := P.nonempty_of_neZero
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hg u₀)
  have ig : Integrable g P := Integrable.of_bound mg.aestronglyMeasurable δ (Eventually.of_forall hg)
  have ig2 : Integrable (fun u => g u ^ 2) P := Integrable.of_bound (mg.pow_const 2).aestronglyMeasurable (δ ^ 2)
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg u) 2)
  have ie : Integrable (fun u => Real.exp (g u)) P := Integrable.of_bound mg.exp.aestronglyMeasurable (Real.exp δ)
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hg u)))
  -- the pointwise remainder
  have pt (u : U) : |Real.exp (g u) - (1 + g u + g u ^ 2 / 2)| ≤ δ ^ 3 / 4 := by
    have a := Real.exp_bound (x := g u) ((hg u).trans (by linarith)) (n := 3) (by norm_num)
    have s : ∑ m ∈ Finset.range 3, g u ^ m / (m.factorial : ℝ) = 1 + g u + g u ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [s] at a
    refine a.trans ?_
    have b : |g u| ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hg u) 3
    have c : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ) ≤ 1 / 4 := by norm_num [Nat.factorial]
    calc |g u| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)) ≤ δ ^ 3 * (1 / 4) :=
          mul_le_mul b c (by positivity) (by positivity)
      _ = _ := by ring
  set m := ∫ u, g u ∂P with hm
  set s := ∫ u, g u ^ 2 ∂P with hs
  set A := (∫ u, Real.exp (g u) ∂P) - 1 with hA
  have e1 : ∫ u, (Real.exp (g u) - (1 + g u + g u ^ 2 / 2)) ∂P = A - m - s / 2 := by
    have i1 : Integrable (fun u => 1 + g u) P := (integrable_const 1).add ig
    have i2 : Integrable (fun u => 1 + g u + g u ^ 2 / 2) P := i1.add (ig2.div_const 2)
    rw [integral_sub ie i2, integral_add i1 (ig2.div_const 2), integral_add (integrable_const 1) ig, integral_div]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, hA]
    ring
  have r1 : |A - m - s / 2| ≤ δ ^ 3 / 4 := by
    rw [← e1]
    exact mean_le pt
  have hm' : |m| ≤ δ := mean_le hg
  have hs0 : 0 ≤ s := integral_nonneg fun u => sq_nonneg _
  have hs' : s ≤ δ ^ 2 := (le_abs_self _).trans (mean_le fun u => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg u) 2)
  have δ3 : δ ^ 3 ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg δ]
  have δ2 : δ ^ 2 ≤ δ / 4 := by nlinarith
  obtain ⟨r1a, r1b⟩ := abs_le.mp r1
  obtain ⟨ma, mb⟩ := abs_le.mp hm'
  -- the logarithm
  have hA1 : |A| ≤ 6 / 5 * δ := by rw [abs_le]; constructor <;> nlinarith
  have hA2 : |-A| < 1 := by rw [abs_neg]; linarith
  have l := Real.abs_log_sub_add_sum_range_le hA2 2
  have s2 : ∑ i ∈ Finset.range 2, (-A) ^ (i + 1) / ((i : ℝ) + 1) = -A + A ^ 2 / 2 := by
    simp [Finset.sum_range_succ]; ring
  rw [s2, sub_neg_eq_add, abs_neg] at l
  have l' : |-A + A ^ 2 / 2 + Real.log (1 + A)| ≤ 5 / 2 * δ ^ 3 := by
    refine l.trans ?_
    have q : |A| ^ 3 ≤ (6 / 5 * δ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hA1 3
    have p : 7 / 10 ≤ 1 - |A| := by linarith
    rw [div_le_iff₀ (by linarith)]
    have t : 0 ≤ δ ^ 3 := by positivity
    calc |A| ^ (2 + 1) ≤ (6 / 5 * δ) ^ 3 := q
      _ ≤ 5 / 2 * δ ^ 3 * (7 / 10) := by ring_nf; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)
  have e2 : 1 + A = ∫ u, Real.exp (g u) ∂P := by rw [hA]; ring
  rw [e2] at l'
  -- the square of the mean
  have d1 : |A - m| ≤ 9 / 16 * δ ^ 2 := by rw [abs_le]; constructor <;> nlinarith
  have d2 : |A + m| ≤ 11 / 5 * δ := (abs_add_le _ _).trans (by linarith)
  have d3 : |A ^ 2 - m ^ 2| ≤ 9 / 16 * δ ^ 2 * (11 / 5 * δ) := by
    have : A ^ 2 - m ^ 2 = (A - m) * (A + m) := by ring
    rw [this, abs_mul]
    exact mul_le_mul d1 d2 (abs_nonneg _) (by positivity)
  obtain ⟨la, lb⟩ := abs_le.mp l'
  obtain ⟨da, db⟩ := abs_le.mp d3
  have t : 0 ≤ δ ^ 3 := by positivity
  have t' : 9 / 16 * δ ^ 2 * (11 / 5 * δ) = 99 / 80 * δ ^ 3 := by ring
  rw [t'] at da db
  rw [abs_le]
  constructor <;> linarith
end taylor

section rows
variable {U : Type*} [MeasurableSpace U] {Z : Type*} [MeasurableSpace Z]

/-- Log normalizer of a potential. -/
def lz (σ : Measure U) (w : U → ℝ) : ℝ := Real.log (∫ u, Real.exp (w u) ∂σ)

/-- A bounded centered row potential. -/
structure Row (ζ : Measure Z) (φ : Z → U → ℝ) (B : ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  bdd : ∀ z u, |φ z u| ≤ B
  mean : ∀ u, ∫ z, φ z u ∂ζ = 0

variable {σ : Measure U} [IsProbabilityMeasure σ] {ζ : Measure Z} [IsProbabilityMeasure ζ] {φ : Z → U → ℝ} {B : ℝ}

theorem exp_int {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) (P : Measure U) [IsFiniteMeasure P] :
    Integrable (fun u => Real.exp (w u)) P :=
  Integrable.of_bound mw.exp.aestronglyMeasurable (Real.exp C)
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hw u)))

theorem lz_bound {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) : |lz σ w| ≤ C := by
  have p : 0 < ∫ u, Real.exp (w u) ∂σ := integral_exp_pos (exp_int mw hw σ)
  have a : ∫ u, Real.exp (w u) ∂σ ≤ Real.exp C := by
    refine (integral_mono (exp_int mw hw σ) (integrable_const _) fun u => Real.exp_le_exp.mpr (abs_le.mp (hw u)).2).trans ?_
    simp
  have b : Real.exp (-C) ≤ ∫ u, Real.exp (w u) ∂σ := by
    refine le_trans ?_ (integral_mono (integrable_const _) (exp_int mw hw σ) fun u => Real.exp_le_exp.mpr (abs_le.mp (hw u)).1)
    simp
  rw [lz, abs_le]
  constructor
  · have := Real.log_le_log (Real.exp_pos _) b; rwa [Real.log_exp] at this
  · have := Real.log_le_log p a; rwa [Real.log_exp] at this

/-- The normalizer after a change of the potential, under the tilted law. -/
theorem lz_add {w g : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) (mg : Measurable g) {D : ℝ} (hg : ∀ u, |g u| ≤ D) :
    lz σ (fun u => w u + g u) = lz σ w + Real.log (∫ u, Real.exp (g u) ∂σ.tilted w) := by
  have p : 0 < ∫ u, Real.exp (w u) ∂σ := integral_exp_pos (exp_int mw hw σ)
  have i := exp_int mw hw σ
  have h : IsProbabilityMeasure (σ.tilted w) := isProbabilityMeasure_tilted i
  have q : 0 < ∫ u, Real.exp (g u) ∂σ.tilted w := integral_exp_pos (exp_int mg hg _)
  rw [lz, lz, ← Real.log_mul p.ne' q.ne', integral_tilted]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_eq_mul]
  rw [Real.exp_add]
  field_simp

/-- The variance of a row under a law on states, averaged over the row. -/
def vari (ζ : Measure Z) (φ : Z → U → ℝ) (P : Measure U) : ℝ := ∫ z, ((∫ u, φ z u ^ 2 ∂P) - (∫ u, φ z u ∂P) ^ 2) ∂ζ

namespace Row
variable (h : Row ζ φ B)
include h

theorem B0 [Nonempty Z] [Nonempty U] : 0 ≤ B := (abs_nonneg _).trans (h.bdd (Classical.arbitrary Z) (Classical.arbitrary U))
theorem left (z : Z) : Measurable (φ z) := h.meas.comp measurable_prodMk_left

variable {P : Measure U} [IsProbabilityMeasure P]

theorem avg_meas : Measurable fun z => ∫ u, φ z u ∂P := h.meas.stronglyMeasurable.integral_prod_right.measurable
theorem avg_bdd (z : Z) : |∫ u, φ z u ∂P| ≤ B := mean_le (h.bdd z)
theorem sq_le (z : Z) (u : U) : |φ z u ^ 2| ≤ B ^ 2 := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h.bdd z u) 2
theorem sq_meas : Measurable fun z => ∫ u, φ z u ^ 2 ∂P := (h.meas.pow_const 2).stronglyMeasurable.integral_prod_right.measurable
theorem sq_bdd (z : Z) : |∫ u, φ z u ^ 2 ∂P| ≤ B ^ 2 := mean_le (h.sq_le z)
theorem avg_int : Integrable (fun z => ∫ u, φ z u ∂P) ζ := Integrable.of_bound h.avg_meas.aestronglyMeasurable B (Eventually.of_forall h.avg_bdd)
theorem avg_sq_int : Integrable (fun z => (∫ u, φ z u ∂P) ^ 2) ζ :=
  Integrable.of_bound (h.avg_meas.pow_const 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h.avg_bdd z) 2)
theorem sq_int : Integrable (fun z => ∫ u, φ z u ^ 2 ∂P) ζ := Integrable.of_bound h.sq_meas.aestronglyMeasurable (B ^ 2) (Eventually.of_forall h.sq_bdd)

theorem avg_zero : ∫ z, ∫ u, φ z u ∂P ∂ζ = 0 := by
  have i : Integrable (Function.uncurry φ) (ζ.prod P) :=
    Integrable.of_bound h.meas.aestronglyMeasurable B (Eventually.of_forall fun p => h.bdd p.1 p.2)
  rw [integral_integral_swap i]
  simp [h.mean]

theorem vari_eq : vari ζ φ P = (∫ z, ∫ u, φ z u ^ 2 ∂P ∂ζ) - ∫ z, (∫ u, φ z u ∂P) ^ 2 ∂ζ := integral_sub h.sq_int h.avg_sq_int

theorem vari_le : |vari ζ φ P| ≤ B ^ 2 := by
  have e (z : Z) : ‖(∫ u, φ z u ^ 2 ∂P) - (∫ u, φ z u ∂P) ^ 2‖ ≤ B ^ 2 := by
    have a := abs_le.mp (h.sq_bdd (P := P) z)
    have b : (∫ u, φ z u ∂P) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h.avg_bdd z) 2
    have c : 0 ≤ ∫ u, φ z u ^ 2 ∂P := integral_nonneg fun u => sq_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (∫ u, φ z u ∂P)]
  exact mean_le e

/-- **Two rows.** Their mean contribution is the variance times half the sum of the squared sizes. -/
theorem pair {a b : ℝ} (hab : (|a| + |b|) * B ≤ 1 / 4) :
    |(∫ z, ∫ z', Real.log (∫ u, Real.exp (a * φ z u + b * φ z' u) ∂P) ∂ζ ∂ζ) - (a ^ 2 + b ^ 2) / 2 * vari ζ φ P| ≤ 4 * ((|a| + |b|) * B) ^ 3 := by
  set δ := (|a| + |b|) * B with hδ
  have bd (z z' : Z) (u : U) : |a * φ z u + b * φ z' u| ≤ δ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hδ, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.bdd _ _) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (h.bdd _ _) (abs_nonneg _))
  have mg (z z' : Z) : Measurable fun u => a * φ z u + b * φ z' u := ((h.left z).const_mul a).add ((h.left z').const_mul b)
  have t (z z' : Z) := log_taylor (P := P) (mg z z') (bd z z') hab
  let T (z z' : Z) : ℝ := (∫ u, (a * φ z u + b * φ z' u) ∂P) + ((∫ u, (a * φ z u + b * φ z' u) ^ 2 ∂P) - (∫ u, (a * φ z u + b * φ z' u) ∂P) ^ 2) / 2
  have iu (z : Z) : Integrable (φ z) P := Integrable.of_bound (h.left z).aestronglyMeasurable B (Eventually.of_forall (h.bdd z))
  have iu2 (z : Z) : Integrable (fun u => φ z u ^ 2) P := Integrable.of_bound ((h.left z).pow_const 2).aestronglyMeasurable (B ^ 2) (Eventually.of_forall (h.sq_le z))
  have iuu (z z' : Z) : Integrable (fun u => φ z u * φ z' u) P :=
    Integrable.of_bound ((h.left z).mul (h.left z')).aestronglyMeasurable (B * B) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (h.bdd _ _) (h.bdd _ _) (abs_nonneg _) ((abs_nonneg _).trans (h.bdd z u)))
  let q (z : Z) : ℝ := ∫ u, φ z u ∂P
  let s (z : Z) : ℝ := ∫ u, φ z u ^ 2 ∂P
  let c (z z' : Z) : ℝ := ∫ u, φ z u * φ z' u ∂P
  have Te (z z' : Z) : T z z' = a * q z + b * q z' + (a ^ 2 * (s z - q z ^ 2) + b ^ 2 * (s z' - q z' ^ 2) + 2 * a * b * (c z z' - q z * q z')) / 2 := by
    have e1 : ∫ u, (a * φ z u + b * φ z' u) ∂P = a * q z + b * q z' := by
      rw [integral_add ((iu z).const_mul a) ((iu z').const_mul b), integral_const_mul, integral_const_mul]
    have e2 : ∫ u, (a * φ z u + b * φ z' u) ^ 2 ∂P = a ^ 2 * s z + 2 * a * b * c z z' + b ^ 2 * s z' := by
      have e (u : U) : (a * φ z u + b * φ z' u) ^ 2 = a ^ 2 * φ z u ^ 2 + 2 * a * b * (φ z u * φ z' u) + b ^ 2 * φ z' u ^ 2 := by ring
      simp only [e]
      have i1 : Integrable (fun u => a ^ 2 * φ z u ^ 2 + 2 * a * b * (φ z u * φ z' u)) P := ((iu2 z).const_mul _).add ((iuu z z').const_mul _)
      rw [integral_add i1 ((iu2 z').const_mul _), integral_add ((iu2 z).const_mul _) ((iuu z z').const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    change (∫ u, (a * φ z u + b * φ z' u) ∂P) + ((∫ u, (a * φ z u + b * φ z' u) ^ 2 ∂P) - (∫ u, (a * φ z u + b * φ z' u) ∂P) ^ 2) / 2 = _
    rw [e1, e2]; ring
  -- means over the second row
  have q0 : ∫ z, q z ∂ζ = 0 := h.avg_zero
  have iq : Integrable q ζ := h.avg_int
  have iq2 : Integrable (fun z => q z ^ 2) ζ := h.avg_sq_int
  have is : Integrable s ζ := h.sq_int
  have mc : Measurable (Function.uncurry c) := by
    have : Measurable fun p : (Z × Z) × U => φ p.1.1 p.2 * φ p.1.2 p.2 :=
      (h.meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul (h.meas.comp (measurable_fst.snd.prodMk measurable_snd))
    exact this.stronglyMeasurable.integral_prod_right.measurable
  have bc (z z' : Z) : |c z z'| ≤ B * B := mean_le fun u => by
    rw [abs_mul]; exact mul_le_mul (h.bdd _ _) (h.bdd _ _) (abs_nonneg _) ((abs_nonneg _).trans (h.bdd z u))
  have ic (z : Z) : Integrable (c z) ζ := Integrable.of_bound (mc.comp measurable_prodMk_left).aestronglyMeasurable (B * B) (Eventually.of_forall (bc z))
  have c0 (z : Z) : ∫ z', c z z' ∂ζ = 0 := by
    have i : Integrable (Function.uncurry fun z' u => φ z u * φ z' u) (ζ.prod P) :=
      Integrable.of_bound (((h.left z).comp measurable_snd).mul h.meas).aestronglyMeasurable (B * B) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs]; change |φ z p.2 * φ p.1 p.2| ≤ _
        rw [abs_mul]; exact mul_le_mul (h.bdd _ _) (h.bdd _ _) (abs_nonneg _) ((abs_nonneg _).trans (h.bdd z p.2)))
    change ∫ z', ∫ u, φ z u * φ z' u ∂P ∂ζ = 0
    rw [integral_integral_swap i]
    simp [integral_const_mul, h.mean]
  let v (z : Z) : ℝ := s z - q z ^ 2
  have iv : Integrable v ζ := is.sub iq2
  have hv : ∫ z, v z ∂ζ = vari ζ φ P := rfl
  have T1 (z : Z) : ∫ z', T z z' ∂ζ = a * q z + a ^ 2 / 2 * v z + b ^ 2 / 2 * vari ζ φ P := by
    have e (z' : Z) : T z z' = (a * q z + a ^ 2 / 2 * v z) + ((b * q z' + b ^ 2 / 2 * v z') + (a * b * c z z' - a * b * q z * q z')) := by
      rw [Te]; ring
    simp only [e]
    have i1 : Integrable (fun z' => b * q z' + b ^ 2 / 2 * v z') ζ := (iq.const_mul b).add (iv.const_mul _)
    have i2 : Integrable (fun z' => a * b * c z z' - a * b * q z * q z') ζ := ((ic z).const_mul _).sub (iq.const_mul _)
    have i3 : Integrable (fun z' => b * q z' + b ^ 2 / 2 * v z' + (a * b * c z z' - a * b * q z * q z')) ζ := i1.add i2
    rw [integral_add (integrable_const _) i3, integral_add i1 i2, integral_add (iq.const_mul b) (iv.const_mul _),
      integral_sub ((ic z).const_mul _) (iq.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, q0, c0, hv]
    simp
  have T2 : ∫ z, ∫ z', T z z' ∂ζ ∂ζ = (a ^ 2 + b ^ 2) / 2 * vari ζ φ P := by
    simp only [T1]
    have i1 : Integrable (fun z => a * q z + a ^ 2 / 2 * v z) ζ := (iq.const_mul a).add (iv.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_add (iq.const_mul a) (iv.const_mul _), integral_const_mul, integral_const_mul, q0, hv]
    simp only [integral_const, probReal_univ, smul_eq_mul]; ring
  -- integrability of the logarithm
  let Lg (z z' : Z) : ℝ := Real.log (∫ u, Real.exp (a * φ z u + b * φ z' u) ∂P)
  have mL : Measurable (Function.uncurry Lg) := by
    have : Measurable fun p : (Z × Z) × U => Real.exp (a * φ p.1.1 p.2 + b * φ p.1.2 p.2) :=
      (((h.meas.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul a).add ((h.meas.comp (measurable_fst.snd.prodMk measurable_snd)).const_mul b)).exp
    exact this.stronglyMeasurable.integral_prod_right.measurable.log
  have bL (z z' : Z) : |Lg z z'| ≤ δ := lz_bound (σ := P) (mg z z') (bd z z')
  have iL : Integrable (Function.uncurry Lg) (ζ.prod ζ) := Integrable.of_bound mL.aestronglyMeasurable δ (Eventually.of_forall fun p => bL p.1 p.2)
  have mq : Measurable q := h.avg_meas
  have ms : Measurable s := h.sq_meas
  have mT : Measurable (Function.uncurry T) := by
    have e : Function.uncurry T = fun p : Z × Z => a * q p.1 + b * q p.2 + (a ^ 2 * (s p.1 - q p.1 ^ 2) + b ^ 2 * (s p.2 - q p.2 ^ 2) + 2 * a * b * (c p.1 p.2 - q p.1 * q p.2)) / 2 := by
      funext p; exact Te p.1 p.2
    rw [e]
    have m1 : Measurable fun p : Z × Z => q p.1 := mq.comp measurable_fst
    have m2 : Measurable fun p : Z × Z => q p.2 := mq.comp measurable_snd
    have m3 : Measurable fun p : Z × Z => s p.1 := ms.comp measurable_fst
    have m4 : Measurable fun p : Z × Z => s p.2 := ms.comp measurable_snd
    have m5 : Measurable fun p : Z × Z => c p.1 p.2 := mc
    fun_prop
  have dT (z z' : Z) : |Lg z z' - T z z'| ≤ 4 * δ ^ 3 := by
    have := t z z'
    rwa [sub_sub] at this
  have iT : Integrable (Function.uncurry T) (ζ.prod ζ) := by
    refine Integrable.of_bound mT.aestronglyMeasurable (δ + 4 * δ ^ 3) (Eventually.of_forall fun p => ?_)
    have a1 := dT p.1 p.2
    have a2 := bL p.1 p.2
    rw [abs_sub_comm] at a1
    have a3 := abs_add_le (T p.1 p.2 - Lg p.1 p.2) (Lg p.1 p.2)
    rw [sub_add_cancel] at a3
    change |T p.1 p.2| ≤ _
    linarith
  rw [← T2]
  change |(∫ z, ∫ z', Lg z z' ∂ζ ∂ζ) - ∫ z, ∫ z', T z z' ∂ζ ∂ζ| ≤ _
  rw [integral_integral iL, integral_integral iT]
  have e : (∫ p, Lg p.1 p.2 ∂ζ.prod ζ) - ∫ p, T p.1 p.2 ∂ζ.prod ζ = ∫ p, (Lg p.1 p.2 - T p.1 p.2) ∂ζ.prod ζ := (integral_sub iL iT).symm
  rw [e]
  exact mean_le fun p => dT p.1 p.2
end Row
end rows
end GaussianCenters
#print axioms GaussianCenters.log_taylor
#print axioms GaussianCenters.Row.pair
