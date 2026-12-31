import FiveHalf
import PursuitLogMean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
/-! Small potentials in the recursion of the pressure formula. A chain of logarithmic means of a small
function is its mean plus half of the variances gained in the steps, weighted by the masses. -/
open MeasureTheory Set Filter
open Projection.Law
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- A measurable function with values in `[-δ, δ]`. -/
structure Within (δ : ℝ) (f : E → ℝ) : Prop where
  meas : Measurable f
  le : ∀ x, |f x| ≤ δ

theorem Within.bdd {δ : ℝ} {f : E → ℝ} (h : Within δ f) : Bdd f := ⟨h.meas, δ, h.le⟩
theorem Within.shift {δ : ℝ} {f : E → ℝ} (h : Within δ f) (x : E) : Within δ fun g => f (x + g) := ⟨h.meas.comp (measurable_const_add x), fun _ => h.le _⟩
theorem Within.sq {δ : ℝ} {f : E → ℝ} (h : Within δ f) : Within (δ ^ 2) fun x => f x ^ 2 :=
  ⟨h.meas.pow_const 2, fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h.le x) 2⟩
theorem Within.int {δ : ℝ} {f : E → ℝ} (h : Within δ f) (γ : Measure E) [IsFiniteMeasure γ] : Integrable f γ := bdd_int h.meas h.le

/-- Average over a shift. -/
theorem Within.avg {δ : ℝ} {f : E → ℝ} (h : Within δ f) (γ : Measure E) [IsProbabilityMeasure γ] : Within δ fun x => ∫ g, f (x + g) ∂γ where
  meas := by
    have m : Measurable (Function.uncurry fun x g => f (x + g)) := h.meas.comp measurable_add
    exact (m.stronglyMeasurable.integral_prod_right (ν := γ)).measurable
  le x := mean_le fun _ => h.le _

/-- The mean along a chain. -/
def flat : List (ℝ × Measure E) → (E → ℝ) → E → ℝ
  | [], f => f
  | s :: l, f => fun x => ∫ g, flat l f (x + g) ∂s.2

/-- The variances gained in the steps of a chain, weighted by the masses. -/
def gained : List (ℝ × Measure E) → (E → ℝ) → E → ℝ
  | [], _ => fun _ => 0
  | s :: l, f => fun x => (∫ g, gained l f (x + g) ∂s.2) + s.1 * ((∫ g, flat l f (x + g) ^ 2 ∂s.2) - (∫ g, flat l f (x + g) ∂s.2) ^ 2)

variable {l : List (ℝ × Measure E)} {δ : ℝ} {f : E → ℝ}

theorem Good.tail {s : ℝ × Measure E} (h : Good (s :: l)) : Good l := fun t ht => h t (List.mem_cons_of_mem _ ht)

theorem flat_within (h : Within δ f) : ∀ {l : List (ℝ × Measure E)}, Good l → Within δ (flat l f)
  | [], _ => h
  | s :: l, hl => by
    have := (hl s List.mem_cons_self).2
    exact (flat_within h (Good.tail hl)).avg s.2

theorem var_nonneg {γ : Measure E} [IsProbabilityMeasure γ] {u : E → ℝ} (h : Within δ u) : 0 ≤ (∫ g, u g ^ 2 ∂γ) - (∫ g, u g ∂γ) ^ 2 := by
  have i := h.int γ
  have i2 := h.sq.int γ
  have e : ∫ g, (u g - ∫ g, u g ∂γ) ^ 2 ∂γ = (∫ g, u g ^ 2 ∂γ) - (∫ g, u g ∂γ) ^ 2 := by
    set m := ∫ g, u g ∂γ with hm
    have q (g : E) : (u g - m) ^ 2 = u g ^ 2 - 2 * m * u g + m ^ 2 := by ring
    simp only [q]
    have i3 : Integrable (fun g => u g ^ 2 - 2 * m * u g) γ := i2.sub (i.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub i2 (i.const_mul _), integral_const_mul, ← hm]
    simp only [integral_const, probReal_univ, smul_eq_mul]; ring
  rw [← e]; exact integral_nonneg fun g => sq_nonneg _

/-- The gained variance is measurable, nonnegative and at most the whole variance. -/
theorem gained_bounds (h : Within δ f) : ∀ {l : List (ℝ × Measure E)}, Good l → (∀ s ∈ l, s.1 ≤ 1) →
    Measurable (gained l f) ∧ ∀ x, 0 ≤ gained l f x ∧ gained l f x ≤ flat l (fun x => f x ^ 2) x - flat l f x ^ 2
  | [], _, _ => ⟨measurable_const, fun x => by simp [gained, flat]⟩
  | s :: l, hl, h1 => by
    have ps := (hl s List.mem_cons_self).2
    have s0 := (hl s List.mem_cons_self).1
    have s1 := h1 s List.mem_cons_self
    have hl' := Good.tail hl
    obtain ⟨m, b⟩ := gained_bounds h hl' fun t ht => h1 t (List.mem_cons_of_mem _ ht)
    have w := flat_within h hl'
    have w2 := flat_within h.sq hl'
    have wg : Within (δ ^ 2) (gained l f) := ⟨m, fun x => by
      rw [abs_of_nonneg (b x).1]
      exact (b x).2.trans ((sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans (w2.le x)))⟩
    refine ⟨(wg.avg s.2).meas.add (((w.sq.avg s.2).meas.sub ((w.avg s.2).meas.pow_const 2)).const_mul _), fun x => ?_⟩
    have v := var_nonneg (γ := s.2) (w.shift x)
    refine ⟨add_nonneg (integral_nonneg fun g => (b _).1) (mul_nonneg s0 v), ?_⟩
    have i1 := (w2.shift x).int s.2
    have i2 := (w.shift x).sq.int s.2
    have a : ∫ g, gained l f (x + g) ∂s.2 ≤ (∫ g, flat l (fun x => f x ^ 2) (x + g) ∂s.2) - ∫ g, flat l f (x + g) ^ 2 ∂s.2 := by
      rw [← integral_sub i1 i2]
      exact integral_mono ((wg.shift x).int s.2) (i1.sub i2) fun g => (b _).2
    have c := mul_le_mul_of_nonneg_right s1 v
    simp only [gained, flat]
    linarith

theorem gained_within (h : Within δ f) (hl : Good l) (h1 : ∀ s ∈ l, s.1 ≤ 1) : Within (δ ^ 2) (gained l f) := by
  obtain ⟨m, b⟩ := gained_bounds h hl h1
  refine ⟨m, fun x => ?_⟩
  rw [abs_of_nonneg (b x).1]
  exact (b x).2.trans ((sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans ((flat_within h.sq hl).le x)))

theorem small_change {δ U V : ℝ} (hδ : δ ≤ 1 / 8) (δ0 : 0 ≤ δ) (bU : |U| ≤ δ) (bV : |V| ≤ δ ^ 2) : |(U + V / 2) ^ 2 - U ^ 2| ≤ 17 / 16 * δ ^ 3 := by
  have q : (U + V / 2) ^ 2 - U ^ 2 = U * V + V ^ 2 / 4 := by ring
  have p3 := pow_nonneg δ0 3
  rw [q]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_pow, show |(4:ℝ)| = 4 by norm_num]
  have c1 : |U| * |V| ≤ δ * δ ^ 2 := mul_le_mul bU bV (abs_nonneg _) δ0
  have c2 : |V| ^ 2 ≤ (δ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) bV 2
  have c3 : (δ ^ 2) ^ 2 ≤ δ ^ 3 * (1 / 8) := by
    have : (δ ^ 2) ^ 2 = δ ^ 3 * δ := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hδ p3
  have c4 : δ * δ ^ 2 = δ ^ 3 := by ring
  linarith

theorem small_total {δ m G U V S S' : ℝ} (δ0 : 0 ≤ δ) (m0 : 0 < m) (m1 : m ≤ 1)
    (t : |G - m * (U + V / 2) - (m ^ 2 * S' - (m * (U + V / 2)) ^ 2) / 2| ≤ 4 * (m * (17 / 16 * δ)) ^ 3)
    (bS : |S' - S| ≤ 17 / 16 * δ ^ 3) (bD : |(U + V / 2) ^ 2 - U ^ 2| ≤ 17 / 16 * δ ^ 3) :
    |m⁻¹ * G - U - V / 2 - m / 2 * (S - U ^ 2)| ≤ 8 * δ ^ 3 := by
  have p3 := pow_nonneg δ0 3
  have k : m⁻¹ * G - U - V / 2 - m / 2 * (S - U ^ 2) = m⁻¹ * (G - m * (U + V / 2) - (m ^ 2 * S' - (m * (U + V / 2)) ^ 2) / 2) + m / 2 * ((S' - S) - ((U + V / 2) ^ 2 - U ^ 2)) := by
    field_simp; ring
  rw [k]
  refine (abs_add_le _ _).trans ?_
  have a1 : |m⁻¹ * (G - m * (U + V / 2) - (m ^ 2 * S' - (m * (U + V / 2)) ^ 2) / 2)| ≤ 5 * δ ^ 3 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr m0)]
    refine (mul_le_mul_of_nonneg_left t (inv_nonneg.mpr m0.le)).trans ?_
    have : m⁻¹ * (4 * (m * (17 / 16 * δ)) ^ 3) = m ^ 2 * (4 * (17 / 16) ^ 3 * δ ^ 3) := by field_simp
    rw [this]
    have mm : m ^ 2 ≤ 1 := pow_le_one₀ m0.le m1
    refine (mul_le_mul_of_nonneg_right mm (by positivity)).trans ?_
    linarith
  have a2 : |m / 2 * ((S' - S) - ((U + V / 2) ^ 2 - U ^ 2))| ≤ 17 / 16 * δ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ m / 2)]
    have b := (abs_sub (S' - S) ((U + V / 2) ^ 2 - U ^ 2)).trans (add_le_add bS bD)
    refine (mul_le_mul (by linarith : m / 2 ≤ 1 / 2) b (abs_nonneg _) (by norm_num)).trans ?_
    linarith
  linarith

/-- One step of the recursion for a small function with a smaller correction. -/
theorem lm_small {γ : Measure E} [IsProbabilityMeasure γ] {u v : E → ℝ} (hδ : δ ≤ 1 / 8) (hu : Within δ u) (hv : Within (δ ^ 2) v) {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    |lm m γ (fun g => u g + v g / 2) - (∫ g, u g ∂γ) - (∫ g, v g ∂γ) / 2 - m / 2 * ((∫ g, u g ^ 2 ∂γ) - (∫ g, u g ∂γ) ^ 2)| ≤ 8 * δ ^ 3 := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans (hu.le 0)
  have e1 : ∫ g, (u g + v g / 2) ∂γ = (∫ g, u g ∂γ) + (∫ g, v g ∂γ) / 2 := by rw [integral_add (hu.int γ) ((hv.int γ).div_const 2), integral_div]
  rcases m0.eq_or_lt with rfl | m0'
  · rw [lm, if_pos rfl, e1]
    have : (∫ g, u g ∂γ) + (∫ g, v g ∂γ) / 2 - (∫ g, u g ∂γ) - (∫ g, v g ∂γ) / 2 - 0 / 2 * ((∫ g, u g ^ 2 ∂γ) - (∫ g, u g ∂γ) ^ 2) = 0 := by ring
    rw [this, abs_zero]; positivity
  have w : Within (17 / 16 * δ) fun g => u g + v g / 2 := ⟨hu.meas.add (hv.meas.div_const 2), fun g => by
    have a := hu.le g
    have b := hv.le g
    have c := abs_add_le (u g) (v g / 2)
    rw [abs_div, abs_two] at c
    have : δ ^ 2 ≤ δ * (1 / 8) := by rw [sq]; exact mul_le_mul_of_nonneg_left hδ δ0
    linarith⟩
  have mδ : m * (17 / 16 * δ) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_right m1 (by positivity)).trans ?_
    linarith
  have t := log_taylor (P := γ) (g := fun g => m * (u g + v g / 2)) (δ := m * (17 / 16 * δ)) (w.meas.const_mul m)
    (fun g => by rw [abs_mul, abs_of_pos m0']; exact mul_le_mul_of_nonneg_left (w.le g) m0) mδ
  have e2 : ∫ g, m * (u g + v g / 2) ∂γ = m * ((∫ g, u g ∂γ) + (∫ g, v g ∂γ) / 2) := by rw [integral_const_mul, e1]
  have e3 : ∫ g, (m * (u g + v g / 2)) ^ 2 ∂γ = m ^ 2 * ∫ g, (u g + v g / 2) ^ 2 ∂γ := by rw [← integral_const_mul]; simp only [mul_pow]
  rw [e2, e3] at t
  have bS : |(∫ g, (u g + v g / 2) ^ 2 ∂γ) - ∫ g, u g ^ 2 ∂γ| ≤ 17 / 16 * δ ^ 3 := by
    rw [← integral_sub (w.sq.int γ) (hu.sq.int γ)]
    exact mean_le fun g => small_change hδ δ0 (hu.le g) (hv.le g)
  rw [lm, if_neg m0'.ne']
  exact small_total δ0 m0' m1 t bS (small_change hδ δ0 (mean_le hu.le) (mean_le hv.le))

/-- **Expansion of a chain.** -/
theorem chain_small (hδ : δ ≤ 1 / 8) (h : Within δ f) {L B : ℝ} (hf : Tame L B f) : ∀ {l : List (ℝ × Measure E)}, Good l → (∀ s ∈ l, s.1 ≤ 1) → ∀ x,
    |chain l f x - (flat l f x + gained l f x / 2)| ≤ l.length * (8 * δ ^ 3)
  | [], _, _, x => by simp [chain, flat, gained]
  | s :: l, hl, h1, x => by
    have ps := (hl s List.mem_cons_self).2
    have s0 := (hl s List.mem_cons_self).1
    have s1 := h1 s List.mem_cons_self
    have hl' := Good.tail hl
    have h1' : ∀ t ∈ l, t.1 ≤ 1 := fun t ht => h1 t (List.mem_cons_of_mem _ ht)
    have ih := chain_small hδ h hf hl' h1'
    have w := (flat_within h hl').shift x
    have v := (gained_within h hl' h1').shift x
    have t := lm_small (γ := s.2) hδ w v s0 s1
    have bc := (chain_tame hf hl').bdd_shift x
    have bw : Bdd fun g => flat l f (x + g) + gained l f (x + g) / 2 := by
      have := w.bdd.add (v.bdd.mul (Bdd.const (1 / 2)))
      simpa [div_eq_mul_inv] using this
    have a := lm_le (γ := s.2) (c := l.length * (8 * δ ^ 3)) s0 bc bw fun g => by have := (abs_le.mp (ih (x + g))).2; linarith
    have b := lm_le (γ := s.2) (c := l.length * (8 * δ ^ 3)) s0 bw bc fun g => by have := (abs_le.mp (ih (x + g))).1; linarith
    obtain ⟨t1, t2⟩ := abs_le.mp t
    rw [chain, flat, gained, List.length_cons, abs_le]
    push_cast
    constructor <;> linarith

theorem flat_smul (c : ℝ) (f : E → ℝ) : ∀ (l : List (ℝ × Measure E)) (x : E), flat l (fun x => c * f x) x = c * flat l f x
  | [], _ => rfl
  | s :: l, x => by simp only [flat, flat_smul c f l, integral_const_mul]

theorem gained_smul (c : ℝ) (f : E → ℝ) : ∀ (l : List (ℝ × Measure E)) (x : E), gained l (fun x => c * f x) x = c ^ 2 * gained l f x
  | [], _ => by simp [gained]
  | s :: l, x => by
    simp only [gained, gained_smul c f l, flat_smul c f l, integral_const_mul, mul_pow]; ring
end GaussianCenters
#print axioms GaussianCenters.chain_small
