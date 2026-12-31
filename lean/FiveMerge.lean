import FiveHalf
/-! Repeated halving of the number of rows. The mean log normalizer of `2 ^ j * m` rows of size `a`
is close to that of `m` rows of size `2 ^ (j / 2) * a`. -/
open MeasureTheory Set Filter
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {U : Type} [MeasurableSpace U] {Z : Type} [MeasurableSpace Z]

/-- The mean log normalizer after adding rows of the listed sizes one at a time. -/
def rowlist (σ : Measure U) (ζ : Measure Z) (φ : Z → U → ℝ) : List ℝ → (U → ℝ) → ℝ
  | [], w => lz σ w
  | c :: l, w => ∫ z, rowlist σ ζ φ l (fun u => w u + c * φ z u) ∂ζ

variable {σ : Measure U} [IsProbabilityMeasure σ] {ζ : Measure Z} [IsProbabilityMeasure ζ] {φ : Z → U → ℝ} {B : ℝ}

namespace Row
variable (h : Row ζ φ B)
include h

theorem add_bdd {w : U → ℝ} {C : ℝ} (hw : ∀ u, |w u| ≤ C) (c : ℝ) (z : Z) (u : U) : |w u + c * φ z u| ≤ C + |c| * B := by
  refine (abs_add_le _ _).trans (add_le_add (hw u) ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bdd _ _) (abs_nonneg _)

/-- Joint measurability. -/
theorem list_meas : ∀ (l : List ℝ) {Ω : Type} [MeasurableSpace Ω] {W : Ω → U → ℝ}, Measurable (Function.uncurry W) →
    Measurable fun ω => rowlist σ ζ φ l (W ω)
  | [], Ω, _, W, mW => (mW.exp.stronglyMeasurable.integral_prod_right (ν := σ)).measurable.log
  | c :: l, Ω, _, W, mW => by
    have m : Measurable (Function.uncurry fun (p : Ω × Z) u => W p.1 u + c * φ p.2 u) :=
      (mW.comp (measurable_fst.fst.prodMk measurable_snd)).add ((h.meas.comp (measurable_fst.snd.prodMk measurable_snd)).const_mul c)
    exact ((list_meas l m).stronglyMeasurable.integral_prod_right (ν := ζ)).measurable

theorem list_bdd : ∀ (l : List ℝ) {w : U → ℝ}, Measurable w → ∀ {C : ℝ}, (∀ u, |w u| ≤ C) →
    |rowlist σ ζ φ l w| ≤ C + (l.map fun c => |c| * B).sum
  | [], w, mw, C, hw => by simpa [rowlist] using lz_bound (σ := σ) mw hw
  | c :: l, w, mw, C, hw => by
    rw [List.map_cons, List.sum_cons, ← add_assoc]
    exact mean_le fun z => list_bdd l (mw.add ((h.left z).const_mul c)) (h.add_bdd hw c z)

theorem list_int (l : List ℝ) {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) (c : ℝ) :
    Integrable (fun z => rowlist σ ζ φ l (fun u => w u + c * φ z u)) ζ :=
  bdd_int (h.list_meas l (W := fun z u => w u + c * φ z u) ((mw.comp measurable_snd).add (h.meas.const_mul c)))
    fun z => h.list_bdd l (mw.add ((h.left z).const_mul c)) (h.add_bdd hw c z)

/-- Two rows can be exchanged. -/
theorem list_swap (a b : ℝ) (l : List ℝ) {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) :
    rowlist σ ζ φ (a :: b :: l) w = rowlist σ ζ φ (b :: a :: l) w := by
  simp only [rowlist]
  have m : Measurable (Function.uncurry fun (p : Z × Z) u => w u + a * φ p.1 u + b * φ p.2 u) :=
    ((mw.comp measurable_snd).add ((h.meas.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul a)).add ((h.meas.comp (measurable_fst.snd.prodMk measurable_snd)).const_mul b)
  have i : Integrable (Function.uncurry fun z z' => rowlist σ ζ φ l (fun u => w u + a * φ z u + b * φ z' u)) (ζ.prod ζ) :=
    bdd_int (h.list_meas l m) fun p => h.list_bdd l ((mw.add ((h.left p.1).const_mul a)).add ((h.left p.2).const_mul b)) (h.add_bdd (h.add_bdd hw a p.1) b p.2)
  rw [integral_integral_swap i]
  refine integral_congr_ae (Eventually.of_forall fun z => integral_congr_ae (Eventually.of_forall fun z' => ?_))
  change rowlist σ ζ φ l _ = rowlist σ ζ φ l _
  congr 1; funext u; ring

/-- The order of the rows does not matter. -/
theorem list_perm {l l' : List ℝ} (p : l.Perm l') : ∀ {w : U → ℝ}, Measurable w → ∀ {C : ℝ}, (∀ u, |w u| ≤ C) →
    rowlist σ ζ φ l w = rowlist σ ζ φ l' w := by
  induction p with
  | nil => intros; rfl
  | cons c _ ih =>
    intro w mw C hw
    exact integral_congr_ae (Eventually.of_forall fun z => ih (mw.add ((h.left z).const_mul c)) (h.add_bdd hw c z))
  | swap a b l => intro w mw C hw; exact h.list_swap b a l mw hw
  | trans _ _ i j => intro w mw C hw; exact (i mw hw).trans (j mw hw)

/-- An estimate for the last rows passes to the whole list. -/
theorem list_last {l₁ l₂ : List ℝ} {ε : ℝ} (e : ∀ {w : U → ℝ}, Measurable w → ∀ {C : ℝ}, (∀ u, |w u| ≤ C) → |rowlist σ ζ φ l₁ w - rowlist σ ζ φ l₂ w| ≤ ε) :
    ∀ (l : List ℝ) {w : U → ℝ}, Measurable w → ∀ {C : ℝ}, (∀ u, |w u| ≤ C) → |rowlist σ ζ φ (l ++ l₁) w - rowlist σ ζ φ (l ++ l₂) w| ≤ ε
  | [], w, mw, C, hw => e mw hw
  | c :: l, w, mw, C, hw => by
    have i₁ := h.list_int (σ := σ) (l ++ l₁) mw hw c
    have i₂ := h.list_int (σ := σ) (l ++ l₂) mw hw c
    have s : rowlist σ ζ φ (c :: l ++ l₁) w - rowlist σ ζ φ (c :: l ++ l₂) w =
        ∫ z, (rowlist σ ζ φ (l ++ l₁) (fun u => w u + c * φ z u) - rowlist σ ζ φ (l ++ l₂) (fun u => w u + c * φ z u)) ∂ζ := (integral_sub i₁ i₂).symm
    rw [s]
    exact mean_le fun z => list_last e l (mw.add ((h.left z).const_mul c)) (h.add_bdd hw c z)

/-- Expansion for two rows of any sizes. -/
theorem list_pair {a b : ℝ} (hab : (|a| + |b|) * B ≤ 1 / 4) {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) :
    |rowlist σ ζ φ [a, b] w - (lz σ w + (a ^ 2 + b ^ 2) / 2 * vari ζ φ (σ.tilted w))| ≤ 4 * ((|a| + |b|) * B) ^ 3 := by
  have p : IsProbabilityMeasure (σ.tilted w) := isProbabilityMeasure_tilted (exp_int mw hw σ)
  have t := h.pair (P := σ.tilted w) hab
  let Lg (z z' : Z) : ℝ := Real.log (∫ u, Real.exp (a * φ z u + b * φ z' u) ∂σ.tilted w)
  have bd (z z' : Z) (u : U) : |a * φ z u + b * φ z' u| ≤ (|a| + |b|) * B := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.bdd _ _) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (h.bdd _ _) (abs_nonneg _))
  have mg (z z' : Z) : Measurable fun u => a * φ z u + b * φ z' u := ((h.left z).const_mul a).add ((h.left z').const_mul b)
  have e (z z' : Z) : lz σ (fun u => w u + a * φ z u + b * φ z' u) = lz σ w + Lg z z' := by
    rw [← lz_add mw hw (mg z z') (bd z z')]
    congr 1; funext u; ring
  have mL : Measurable (Function.uncurry Lg) := by
    have : Measurable fun p : (Z × Z) × U => Real.exp (a * φ p.1.1 p.2 + b * φ p.1.2 p.2) :=
      (((h.meas.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul a).add ((h.meas.comp (measurable_fst.snd.prodMk measurable_snd)).const_mul b)).exp
    exact this.stronglyMeasurable.integral_prod_right.measurable.log
  have bL (z z' : Z) : |Lg z z'| ≤ (|a| + |b|) * B := lz_bound (σ := σ.tilted w) (mg z z') (bd z z')
  have s : rowlist σ ζ φ [a, b] w = lz σ w + ∫ z, ∫ z', Lg z z' ∂ζ ∂ζ := by
    simp only [rowlist, e]
    have i1 (z : Z) : Integrable (Lg z) ζ := bdd_int (mL.comp measurable_prodMk_left) (bL z)
    have i2 : Integrable (fun z => ∫ z', Lg z z' ∂ζ) ζ := bdd_int mL.stronglyMeasurable.integral_prod_right.measurable fun z => mean_le (bL z)
    have q (z : Z) : ∫ z', (lz σ w + Lg z z') ∂ζ = lz σ w + ∫ z', Lg z z' ∂ζ := by rw [integral_add (integrable_const _) (i1 z)]; simp
    simp only [q]
    rw [integral_add (integrable_const _) i2]; simp
  rw [s, add_sub_add_left_eq_sub]
  exact t

theorem list_zero (l : List ℝ) (w : U → ℝ) : rowlist σ ζ φ (0 :: l) w = rowlist σ ζ φ l w := by simp [rowlist]

/-- **One exchange.** Two rows of size `a` against one row of size `√2 a`. -/
theorem list_one {a : ℝ} (a0 : 0 ≤ a) (B0 : 0 ≤ B) (hab : a * B ≤ 1 / 8) {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) :
    |rowlist σ ζ φ [a, a] w - rowlist σ ζ φ [√2 * a] w| ≤ 44 * (a * B) ^ 3 := by
  have q2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt zero_le_two
  have q0 : 0 ≤ √(2:ℝ) := Real.sqrt_nonneg 2
  have q3 : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have t0 : 0 ≤ a * B := mul_nonneg a0 B0
  have t1 := h.list_pair (σ := σ) (a := a) (b := a) (by rw [abs_of_nonneg a0]; linarith) mw hw
  have t2 := h.list_pair (σ := σ) (a := 0) (b := √2 * a) (by rw [abs_zero, zero_add, abs_of_nonneg (mul_nonneg q0 a0), mul_assoc]; nlinarith) mw hw
  rw [h.list_zero, abs_zero, zero_add, abs_of_nonneg (mul_nonneg q0 a0)] at t2
  rw [abs_of_nonneg a0] at t1
  have e : (0 ^ 2 + (√2 * a) ^ 2) / 2 = (a ^ 2 + a ^ 2) / 2 := by rw [mul_pow, q2]; ring
  rw [e] at t2
  have b1 : 4 * ((a + a) * B) ^ 3 = 32 * (a * B) ^ 3 := by ring
  have b2 : 4 * (√2 * a * B) ^ 3 ≤ 12 * (a * B) ^ 3 := by
    have : 4 * (√2 * a * B) ^ 3 = 4 * (√2 ^ 2 * √2) * (a * B) ^ 3 := by ring
    rw [this, q2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [b1] at t1
  have t3 := abs_sub_le (rowlist σ ζ φ [a, a] w) (lz σ w + (a ^ 2 + a ^ 2) / 2 * vari ζ φ (σ.tilted w)) (rowlist σ ζ φ [√2 * a] w)
  rw [abs_sub_comm] at t2
  linarith

/-- One more row costs second order. -/
theorem list_drop {a : ℝ} (a0 : 0 ≤ a) (B0 : 0 ≤ B) (hab : a * B ≤ 1 / 8) {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) :
    |rowlist σ ζ φ [a] w - rowlist σ ζ φ [] w| ≤ (a * B) ^ 2 := by
  have p : IsProbabilityMeasure (σ.tilted w) := isProbabilityMeasure_tilted (exp_int mw hw σ)
  have t0 : 0 ≤ a * B := mul_nonneg a0 B0
  have t2 := h.list_pair (σ := σ) (a := 0) (b := a) (by rw [abs_zero, zero_add, abs_of_nonneg a0]; linarith) mw hw
  rw [h.list_zero, abs_zero, zero_add, abs_of_nonneg a0] at t2
  have v := abs_le.mp (h.vari_le (P := σ.tilted w))
  have t := abs_le.mp t2
  have c : (a * B) ^ 3 ≤ (a * B) ^ 2 / 8 := by nlinarith [sq_nonneg (a * B)]
  have v1 : a ^ 2 * vari ζ φ (σ.tilted w) ≤ a ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left v.2 (sq_nonneg _)
  have v2 : a ^ 2 * (-B ^ 2) ≤ a ^ 2 * vari ζ φ (σ.tilted w) := mul_le_mul_of_nonneg_left (by linarith [v.1]) (sq_nonneg _)
  have e : (a * B) ^ 2 = a ^ 2 * B ^ 2 := by ring
  change |rowlist σ ζ φ [a] w - lz σ w| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

/-- **Halving.** -/
theorem list_half {a : ℝ} (a0 : 0 ≤ a) (B0 : 0 ≤ B) (hab : a * B ≤ 1 / 8) : ∀ (n : ℕ) (l : List ℝ) {w : U → ℝ}, Measurable w → ∀ {C : ℝ}, (∀ u, |w u| ≤ C) →
    |rowlist σ ζ φ (l ++ List.replicate (2 * n) a) w - rowlist σ ζ φ (l ++ List.replicate n (√2 * a)) w| ≤ n * (44 * (a * B) ^ 3)
  | 0, l, w, mw, C, hw => by simp
  | n + 1, l, w, mw, C, hw => by
    have s1 := h.list_last (σ := σ) (fun mw _ hw => h.list_one a0 B0 hab mw hw) (l ++ List.replicate (2 * n) a) mw hw
    have s2 := list_half a0 B0 hab n (l ++ [√2 * a]) mw hw
    have p1 : l ++ List.replicate (2 * (n + 1)) a = l ++ List.replicate (2 * n) a ++ [a, a] := by
      rw [List.append_assoc, show [a, a] = List.replicate 2 a from rfl, List.replicate_append_replicate]
      rfl
    have p2 : (l ++ List.replicate (2 * n) a ++ [√2 * a]).Perm (l ++ [√2 * a] ++ List.replicate (2 * n) a) := by
      rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm
    have p3 : l ++ List.replicate (n + 1) (√2 * a) = l ++ [√2 * a] ++ List.replicate n (√2 * a) := by
      rw [List.append_assoc]; rfl
    rw [h.list_perm p2 mw hw] at s1
    rw [p1, p3]
    refine (abs_sub_le _ _ _).trans ((add_le_add s1 s2).trans ?_)
    push_cast; linarith

/-- Any number of extra rows. -/
theorem list_extra {a : ℝ} (a0 : 0 ≤ a) (B0 : 0 ≤ B) (hab : a * B ≤ 1 / 8) {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) (n : ℕ) : ∀ q : ℕ,
    |rowlist σ ζ φ (List.replicate (n + q) a) w - rowlist σ ζ φ (List.replicate n a) w| ≤ q * (a * B) ^ 2
  | 0 => by simp
  | q + 1 => by
    have s1 := h.list_last (σ := σ) (fun mw _ hw => h.list_drop a0 B0 hab mw hw) (List.replicate (n + q) a) mw hw
    have s2 := list_extra a0 B0 hab mw hw n q
    have p1 : List.replicate (n + q) a ++ [a] = List.replicate (n + (q + 1)) a := by
      rw [show [a] = List.replicate 1 a from rfl, List.replicate_append_replicate]; rfl
    rw [p1, List.append_nil] at s1
    refine (abs_sub_le _ _ _).trans ((add_le_add s1 s2).trans ?_)
    push_cast; linarith

/-- **Repeated halving.** The error is of third order in the final size. -/
theorem list_halves {w : U → ℝ} (mw : Measurable w) {C : ℝ} (hw : ∀ u, |w u| ≤ C) (B0 : 0 ≤ B) (m : ℕ) : ∀ (j : ℕ) {a : ℝ}, 0 ≤ a → √2 ^ j * (a * B) ≤ 1 / 8 →
    |rowlist σ ζ φ (List.replicate (2 ^ j * m) a) w - rowlist σ ζ φ (List.replicate m (√2 ^ j * a)) w| ≤ 108 * m * ((√2 ^ j * (a * B)) ^ 3 - √2 ^ (2 * j) * (a * B) ^ 3)
  | 0, a, a0, _ => by simp
  | j + 1, a, a0, hab => by
    have q2 : √2 ^ 2 = (2:ℝ) := Real.sq_sqrt zero_le_two
    have q1 : 1.414 ≤ √(2:ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    have qj : 1 ≤ √(2:ℝ) ^ (j + 1) := one_le_pow₀ (by linarith)
    have t0 : 0 ≤ a * B := mul_nonneg a0 B0
    have hab' : a * B ≤ 1 / 8 := by nlinarith
    have s1 := h.list_half (σ := σ) a0 B0 hab' (2 ^ j * m) [] mw hw
    rw [List.nil_append, List.nil_append] at s1
    have e1 : √2 ^ j * (√2 * a * B) = √2 ^ (j + 1) * (a * B) := by ring
    have s2 := list_halves mw hw B0 m j (a := √2 * a) (by positivity) (by rw [e1]; exact hab)
    rw [show √2 ^ j * (√2 * a) = √2 ^ (j + 1) * a by ring, e1] at s2
    rw [show 2 ^ (j + 1) * m = 2 * (2 ^ j * m) by ring]
    refine (abs_sub_le _ _ _).trans ((add_le_add s1 s2).trans ?_)
    have e2 : (((2 ^ j * m : ℕ)) : ℝ) = √2 ^ (2 * j) * m := by rw [pow_mul, q2]; push_cast; ring
    have e3 : √2 ^ (2 * j) * (√2 * a * B) ^ 3 = √2 ^ (2 * j) * (a * B) ^ 3 * (2 * √2) := by
      have : (√2 * a * B) ^ 3 = √2 ^ 2 * √2 * (a * B) ^ 3 := by ring
      rw [this, q2]; ring
    have e4 : √2 ^ (2 * (j + 1)) * (a * B) ^ 3 = √2 ^ (2 * j) * (a * B) ^ 3 * 2 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, q2]; ring
    rw [e2, e3, e4]
    have n0 : 0 ≤ √(2:ℝ) ^ (2 * j) * (a * B) ^ 3 * m := by positivity
    have k : 44 ≤ 108 * (2 * √2 - 2) := by linarith
    have := mul_le_mul_of_nonneg_left k n0
    linarith

/-- A list of equal rows as one integral. -/
theorem list_pi (a : ℝ) : ∀ (n : ℕ) {w : U → ℝ}, Measurable w → ∀ {C : ℝ}, (∀ u, |w u| ≤ C) →
    rowlist σ ζ φ (List.replicate n a) w = ∫ z : Fin n → Z, lz σ (fun u => w u + ∑ i, a * φ (z i) u) ∂Measure.pi fun _ => ζ
  | 0, w, mw, C, hw => by
    simp only [List.replicate_zero, rowlist, Finset.univ_eq_empty, Finset.sum_empty, add_zero, integral_const, probReal_univ, one_smul]
  | n + 1, w, mw, C, hw => by
    have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ζ) 0).symm
    have mW : Measurable (Function.uncurry fun (z : Fin (n + 1) → Z) u => w u + ∑ i, a * φ (z i) u) :=
      (mw.comp measurable_snd).add (Finset.measurable_fun_sum _ fun i _ => by
        have e : Measurable fun p : (Fin (n + 1) → Z) × U => (p.1 i, p.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
        exact (h.meas.comp e).const_mul a)
    have mF : Measurable fun z : Fin (n + 1) → Z => lz σ (fun u => w u + ∑ i, a * φ (z i) u) := h.list_meas (σ := σ) [] mW
    have bF (z : Fin (n + 1) → Z) : |lz σ (fun u => w u + ∑ i, a * φ (z i) u)| ≤ C + ∑ _i : Fin (n + 1), |a| * B :=
      lz_bound (mw.add (Finset.measurable_fun_sum _ fun i _ => (h.left _).const_mul a)) fun u =>
        (abs_add_le _ _).trans (add_le_add (hw u) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bdd _ _) (abs_nonneg _))))
    rw [List.replicate_succ, rowlist, ← mp.integral_comp' (g := fun z => lz σ (fun u => w u + ∑ i, a * φ (z i) u))]
    have ip : Integrable (fun p : Z × (Fin n → Z) => lz σ (fun u => w u + ∑ i, a * φ ((MeasurableEquiv.piFinSuccAbove (fun _ => Z) 0).symm p i) u)) (ζ.prod (Measure.pi fun _ => ζ)) :=
      bdd_int (mF.comp mp.measurable) fun p => bF _
    rw [integral_prod _ ip]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change rowlist σ ζ φ (List.replicate n a) (fun u => w u + a * φ z u) = _
    refine (list_pi a n (mw.add ((h.left z).const_mul a)) (h.add_bdd hw a z)).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    change lz σ _ = lz σ _
    congr 1; funext u
    rw [Fin.sum_univ_succ, ← add_assoc]
    rfl
end Row
end GaussianCenters
#print axioms GaussianCenters.Row.list_halves
#print axioms GaussianCenters.Row.list_pi
