import FiveHermite
/-! **Gaussian integrals over orthants**: integration by parts in one coordinate, and the derivative in a parameter of the quadratic form. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n : ℕ}

/-- Lebesgue measure on the positive half line. -/
def ray : Measure ℝ := volume.restrict (Ioi 0)
instance : SigmaFinite ray := by unfold ray; infer_instance

/-- Lebesgue measure on the positive orthant. -/
def orth (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => ray
instance : SigmaFinite (orth n) := by unfold orth; infer_instance

/-- The quadratic form of a matrix. -/
def form (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, ∑ j, Q i j * x i * x j
/-- The sum of squares. -/
def sqs (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2
/-- The Gaussian weight. -/
def glow (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := Real.exp (-form Q x / 2)
/-- Uniform positivity of a form. -/
def Stout (Q : Matrix (Fin n) (Fin n) ℝ) : Prop := ∃ ε > 0, ∀ x, ε * sqs x ≤ form Q x

/-- The integral of the weight over the orthant, and the moments of order one and two. -/
def mass (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∫ x, glow Q x ∂orth n
def mean1 (Q : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ := ∫ x, x i * glow Q x ∂orth n
def mean2 (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ := ∫ x, x i * x j * glow Q x ∂orth n

theorem sqs_nonneg (x : Fin n → ℝ) : 0 ≤ sqs x := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem sqs_ge (x : Fin n → ℝ) (i : Fin n) : x i ^ 2 ≤ sqs x := Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
theorem form_cont (Q : Matrix (Fin n) (Fin n) ℝ) : Continuous (form Q) := by unfold form; fun_prop
theorem glow_cont (Q : Matrix (Fin n) (Fin n) ℝ) : Continuous (glow Q) := by unfold glow; exact Real.continuous_exp.comp ((form_cont Q).neg.div_const 2)
theorem glow_pos (Q : Matrix (Fin n) (Fin n) ℝ) (x) : 0 < glow Q x := Real.exp_pos _

/-- The size of a matrix. -/
def girth (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |Q i j|
theorem girth_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ girth Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem two_le (x : Fin n → ℝ) (i j : Fin n) : |x i * x j| ≤ sqs x := by
  rw [abs_mul]
  nlinarith [sqs_ge x i, sqs_ge x j, sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
theorem form_le (Q : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : |form Q x| ≤ girth Q * sqs x := by
  rw [form, girth, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (two_le x i j) (abs_nonneg _)

theorem tame {ε t : ℝ} (h : 0 < ε) (ht : 0 ≤ t) : (1 + t) * Real.exp (-(ε * t) / 2) ≤ (1 + 4 / ε) * Real.exp (-(ε / 4) * t) := by
  have a : 1 + t ≤ (1 + 4 / ε) * Real.exp (ε / 4 * t) := by
    have b := Real.add_one_le_exp (ε / 4 * t)
    have d : t ≤ 4 / ε * Real.exp (ε / 4 * t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h]; nlinarith
    have : 1 ≤ Real.exp (ε / 4 * t) := Real.one_le_exp (by positivity)
    linarith
  calc (1 + t) * Real.exp (-(ε * t) / 2) ≤ (1 + 4 / ε) * Real.exp (ε / 4 * t) * Real.exp (-(ε * t) / 2) := mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem glow_tame {Q : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (e : 0 < ε) (h : ∀ x, ε * sqs x ≤ form Q x) (x : Fin n → ℝ) :
    (1 + sqs x) * glow Q x ≤ (1 + 4 / ε) * Real.exp (-(ε / 4) * sqs x) :=
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [h x])) (by linarith [sqs_nonneg x])).trans (tame e (sqs_nonneg x))

theorem gauss_ray {ε : ℝ} (e : 0 < ε) : Integrable (fun x : Fin n → ℝ => Real.exp (-ε * sqs x)) (orth n) := by
  have a := Integrable.fintype_prod (𝕜 := ℝ) (μ := fun _ : Fin n => ray) (f := fun _ t => Real.exp (-ε * t ^ 2)) fun _ => (integrable_exp_neg_mul_sq e).integrableOn
  refine a.congr (Eventually.of_forall fun x => ?_)
  simp only [sqs, Finset.mul_sum, Real.exp_sum]

/-- Functions of quadratic growth are integrable against the weight. -/
theorem tame_int {Q : Matrix (Fin n) (Fin n) ℝ} (h : Stout Q) {ψ : (Fin n → ℝ) → ℝ} (m : Measurable ψ) {K : ℝ} (b : ∀ x, |ψ x| ≤ K * (1 + sqs x)) : Integrable (fun x => ψ x * glow Q x) (orth n) := by
  obtain ⟨ε, e, h⟩ := h
  refine ((gauss_ray (show 0 < ε / 4 by positivity)).const_mul (|K| * (1 + 4 / ε))).mono' (m.mul (glow_cont Q).measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have p : 0 ≤ 1 + sqs x := by linarith [sqs_nonneg x]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (glow_pos Q x)]
  calc |ψ x| * glow Q x ≤ |K| * (1 + sqs x) * glow Q x := mul_le_mul_of_nonneg_right ((b x).trans (mul_le_mul_of_nonneg_right (le_abs_self K) p)) (glow_pos Q x).le
    _ = |K| * ((1 + sqs x) * glow Q x) := by ring
    _ ≤ |K| * ((1 + 4 / ε) * Real.exp (-(ε / 4) * sqs x)) := mul_le_mul_of_nonneg_left (glow_tame e h x) (abs_nonneg _)
    _ = _ := by ring

theorem mass_int {Q : Matrix (Fin n) (Fin n) ℝ} (h : Stout Q) : Integrable (glow Q) (orth n) := by
  have := tame_int h (ψ := fun _ => 1) measurable_const (K := 1) fun x => by rw [abs_one]; linarith [sqs_nonneg x]
  simpa using this
theorem one_le (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ 1 + sqs x := by nlinarith [sqs_ge x i, sq_abs (x i), abs_nonneg (x i), sq_nonneg (|x i| - 1)]
theorem mean1_int {Q : Matrix (Fin n) (Fin n) ℝ} (h : Stout Q) (i) : Integrable (fun x => x i * glow Q x) (orth n) :=
  tame_int h (measurable_pi_apply i) (K := 1) fun x => by rw [one_mul]; exact one_le x i
theorem mean2_int {Q : Matrix (Fin n) (Fin n) ℝ} (h : Stout Q) (i j) : Integrable (fun x => x i * x j * glow Q x) (orth n) :=
  tame_int h ((measurable_pi_apply i).mul (measurable_pi_apply j)) (K := 1) fun x => by linarith [two_le x i j]

/-- The matrix without one row and the same column. -/
def minor (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) ℝ := Q.submatrix i.succAbove i.succAbove

theorem form_insert {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    form Q (i.insertNth (α := fun _ => ℝ) t y) = Q i i * t ^ 2 + 2 * t * (∑ l, Q i (i.succAbove l) * y l) + form (minor Q i) y := by
  have s (l : Fin n) : Q (i.succAbove l) i = Q i (i.succAbove l) := sy.apply _ _
  simp only [form, minor, submatrix_apply, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Finset.sum_add_distrib, s, Finset.mul_sum]
  have : ∑ x, Q i (i.succAbove x) * y x * t = ∑ x, Q i (i.succAbove x) * t * y x := Finset.sum_congr rfl fun _ _ => by ring
  have k : ∑ x, 2 * t * (Q i (i.succAbove x) * y x) = ∑ x, Q i (i.succAbove x) * t * y x + ∑ x, Q i (i.succAbove x) * t * y x := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this, k]; ring

theorem sqs_insert (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) : sqs (i.insertNth (α := fun _ => ℝ) t y) = t ^ 2 + sqs y := by
  simp [sqs, Fin.sum_univ_succAbove _ i]

theorem Stout.minor {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (h : Stout Q) (i) : Stout (minor Q i) := by
  obtain ⟨ε, e, h⟩ := h
  refine ⟨ε, e, fun y => ?_⟩
  have := h (i.insertNth (α := fun _ => ℝ) 0 y)
  rw [form_insert sy, sqs_insert] at this
  simpa using this
theorem minor_symm {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (i) : (minor Q i).IsSymm := sy.submatrix _

/-- **Integration by parts in one coordinate.** -/
theorem by_parts {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (h : Stout Q) (i : Fin (n + 1)) (a : ℝ) (b : Fin (n + 1) → ℝ) :
    ∫ x, ((a + ∑ j, b j * x j) * (∑ j, Q i j * x j) - b i) * glow Q x ∂orth (n + 1) = ∫ y, (a + ∑ l, b (i.succAbove l) * y l) * glow (minor Q i) y ∂orth n := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ray) i).symm
  set F : (Fin (n + 1) → ℝ) → ℝ := fun x => ((a + ∑ j, b j * x j) * (∑ j, Q i j * x j) - b i) * glow Q x with hF
  have lin (c : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ) : |∑ j, c j * x j| ≤ (∑ j, |c j|) * (1 + sqs x) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (one_le x j) (abs_nonneg _)
  have intF : Integrable F (orth (n + 1)) := by
    have e : F = fun x => a * (∑ j, Q i j * (x j * glow Q x)) + ∑ j, b j * ∑ k, Q i k * (x j * x k * glow Q x) - b i * glow Q x := by
      funext x
      have u : ∑ j, Q i j * (x j * glow Q x) = (∑ j, Q i j * x j) * glow Q x := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      have v (j) : ∑ k, Q i k * (x j * x k * glow Q x) = x j * ((∑ k, Q i k * x k) * glow Q x) := by rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have w (c : ℝ) : ∑ j, b j * (x j * c) = (∑ j, b j * x j) * c := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [u, v, w, hF]; ring
    rw [e]
    exact (((integrable_finsetSum _ fun j _ => (mean1_int h j).const_mul _).const_mul a).add (integrable_finsetSum _ fun j _ => (integrable_finsetSum _ fun k _ => (mean2_int h j k).const_mul _).const_mul _)).sub ((mass_int h).const_mul _)
  have ii := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr intF
  have st := mp.integral_comp' F
  change ∫ x, F x ∂orth (n + 1) = _
  rw [orth, ← st]
  refine (integral_prod_symm _ ii).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [ii.prod_left_ae] with y iy
  set p : ℝ := ∑ l, Q i (i.succAbove l) * y l with hp
  set e : ℝ := a + ∑ l, b (i.succAbove l) * y l with he
  set g : ℝ → ℝ := fun t => (e + b i * t) * Real.exp (-(Q i i * t ^ 2 + 2 * t * p + form (minor Q i) y) / 2) with hg
  have eF (t : ℝ) : F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y)) = ((e + b i * t) * (Q i i * t + p) - b i) * Real.exp (-(Q i i * t ^ 2 + 2 * t * p + form (minor Q i) y) / 2) := by
    have c : (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y) = i.insertNth (α := fun _ => ℝ) t y := rfl
    simp only [c, hF, glow, form_insert sy, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [show a + (b i * t + ∑ l, b (i.succAbove l) * y l) = e + b i * t by rw [he]; ring, ← hp, show -(Q i i * t ^ 2 + 2 * t * ∑ l, Q i (i.succAbove l) * y l + form (minor Q i) y) / 2 = -(Q i i * t ^ 2 + 2 * t * p + form (minor Q i) y) / 2 from rfl]
  have d (t : ℝ) : HasDerivAt (fun t => -g t) (F ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm (t, y))) t := by
    rw [eF]
    have d1 : HasDerivAt (fun t : ℝ => e + b i * t) (b i) t := by simpa using ((hasDerivAt_id t).const_mul (b i)).const_add e
    have d2 : HasDerivAt (fun t : ℝ => -(Q i i * t ^ 2 + 2 * t * p + form (minor Q i) y) / 2) (-(Q i i * t + p)) t := by
      have := (((((hasDerivAt_pow 2 t).const_mul (Q i i)).add (((hasDerivAt_id t).const_mul 2).mul_const p)).add_const (form (minor Q i) y)).neg).div_const 2
      refine this.congr_deriv ?_
      push_cast; ring
    refine (d1.mul d2.exp).neg.congr_deriv ?_
    ring
  have lim : Tendsto (fun t => -g t) atTop (𝓝 0) := by
    obtain ⟨ε, ε0, hε⟩ := h
    have gx (t : ℝ) : g t = (a + ∑ j, b j * (i.insertNth (α := fun _ => ℝ) t y : Fin (n + 1) → ℝ) j) * glow Q (i.insertNth (α := fun _ => ℝ) t y) := by
      simp only [hg, glow, form_insert sy, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      rw [he, hp]; ring_nf
    have bd (t : ℝ) : |-g t| ≤ (|a| + ∑ j, |b j|) * (1 + 4 / ε) * Real.exp (-(ε / 4) * t ^ 2) := by
      set x : Fin (n + 1) → ℝ := i.insertNth (α := fun _ => ℝ) t y with hx
      have p0 : 0 ≤ sqs x := sqs_nonneg x
      have k : |a + ∑ j, b j * x j| ≤ (|a| + ∑ j, |b j|) * (1 + sqs x) := by
        refine (abs_add_le _ _).trans ?_
        rw [add_mul]
        exact add_le_add (le_mul_of_one_le_right (abs_nonneg a) (by linarith)) (lin b x)
      have s0 : 0 ≤ |a| + ∑ j, |b j| := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      rw [abs_neg, gx, abs_mul, abs_of_pos (glow_pos Q x)]
      calc _ ≤ (|a| + ∑ j, |b j|) * (1 + sqs x) * glow Q x := mul_le_mul_of_nonneg_right k (glow_pos Q x).le
        _ = (|a| + ∑ j, |b j|) * ((1 + sqs x) * glow Q x) := by ring
        _ ≤ (|a| + ∑ j, |b j|) * ((1 + 4 / ε) * Real.exp (-(ε / 4) * sqs x)) := mul_le_mul_of_nonneg_left (glow_tame ε0 hε x) s0
        _ ≤ (|a| + ∑ j, |b j|) * ((1 + 4 / ε) * Real.exp (-(ε / 4) * t ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) s0
          have : t ^ 2 ≤ sqs x := by rw [hx, sqs_insert]; linarith [sqs_nonneg y]
          nlinarith
        _ = _ := by ring
    have z : Tendsto (fun t : ℝ => (|a| + ∑ j, |b j|) * (1 + 4 / ε) * Real.exp (-(ε / 4) * t ^ 2)) atTop (𝓝 0) := by
      have q : Tendsto (fun t : ℝ => -(ε / 4) * t ^ 2) atTop atBot := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp q).const_mul ((|a| + ∑ j, |b j|) * (1 + 4 / ε))
    exact squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs]; exact bd t) z
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => d t) iy lim
  refine Eq.trans ?_ (key.trans ?_)
  · rfl
  · simp only [hg, glow, mul_zero, add_zero]
    norm_num

/-- One linear equation for the first moments in each coordinate. -/
theorem parts_one {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (h : Stout Q) (i : Fin (n + 1)) : ∑ j, Q i j * mean1 Q j = mass (minor Q i) := by
  have := by_parts sy h i 1 fun _ => 0
  simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul, sub_zero] at this
  rw [mass, ← this]
  simp only [mean1, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => ((mean1_int h j).const_mul (Q i j)).congr (Eventually.of_forall fun x => by ring)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The equations for the second moments, for two different coordinates. -/
theorem parts_two {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (h : Stout Q) (i : Fin (n + 1)) (l : Fin n) : ∑ k, Q i k * mean2 Q (i.succAbove l) k = mean1 (minor Q i) l := by
  have := by_parts sy h i 0 (Pi.single (i.succAbove l) 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add, (Fin.succAbove_right_injective (p := i)).eq_iff, (Fin.succAbove_ne i l).symm, if_false, sub_zero] at this
  rw [mean1, ← this]
  simp only [mean2, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => ((mean2_int h (i.succAbove l) k).const_mul (Q i k)).congr (Eventually.of_forall fun x => by ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- The equations for the second moments, for one coordinate. -/
theorem parts_same {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (sy : Q.IsSymm) (h : Stout Q) (i : Fin (n + 1)) : ∑ k, Q i k * mean2 Q i k = mass Q := by
  have := by_parts sy h i 0 (Pi.single i 1)
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add, Fin.succAbove_ne i, if_false, Finset.sum_const_zero, integral_zero] at this
  have i1 : Integrable (fun x : Fin (n + 1) → ℝ => ∑ k, Q i k * (x i * x k * glow Q x)) (orth (n + 1)) := integrable_finsetSum _ fun k _ => (mean2_int h i k).const_mul _
  have e : (fun x : Fin (n + 1) → ℝ => (x i * ∑ j, Q i j * x j - 1) * glow Q x) = fun x => ∑ k, Q i k * (x i * x k * glow Q x) - glow Q x := funext fun x => by
    rw [sub_mul, one_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, integral_sub i1 (mass_int h), sub_eq_zero, integral_finsetSum _ fun k _ => (mean2_int h i k).const_mul _] at this
  simp only [integral_const_mul] at this
  exact this

theorem mean2_comm (Q : Matrix (Fin n) (Fin n) ℝ) (i j) : mean2 Q i j = mean2 Q j i := by simp only [mean2, mul_comm]

/-- **The derivative in a parameter of the form.** -/
theorem mass_deriv {P R : Matrix (Fin n) (Fin n) ℝ} {s : ℝ} (h : Stout (P - s • R)) : HasDerivAt (fun s => mass (P - s • R)) ((∑ i, ∑ j, R i j * mean2 (P - s • R) i j) / 2) s := by
  have fm (t : ℝ) (x : Fin n → ℝ) : form (P - t • R) x = form P x - t * form R x := by
    simp only [form, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have int0 := mass_int h
  obtain ⟨ε, e, hε⟩ := h
  have g0 := girth_nonneg R
  set η : ℝ := ε / (2 * (girth R + 1)) with hη
  have η0 : 0 < η := by positivity
  have low (t : ℝ) (ht : t ∈ Metric.ball s η) (x : Fin n → ℝ) : ε / 2 * sqs x ≤ form (P - t • R) x := by
    have a := hε x
    rw [fm] at a ⊢
    have b : |t - s| ≤ η := by have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this; exact this.le
    have c : |(t - s) * form R x| ≤ η * (girth R * sqs x) := by rw [abs_mul]; exact mul_le_mul b (form_le R x) (abs_nonneg _) η0.le
    have d : η * girth R ≤ ε / 2 := by rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have := mul_le_mul_of_nonneg_right d (sqs_nonneg x)
    nlinarith [(abs_le.mp c).2]
  have der (t : ℝ) (x : Fin n → ℝ) : HasDerivAt (fun t => glow (P - t • R) x) (form R x / 2 * glow (P - t • R) x) t := by
    simp only [glow, fm]
    have a : HasDerivAt (fun t : ℝ => -(form P x - t * form R x) / 2) (form R x / 2) t := by
      have := ((((hasDerivAt_id t).mul_const (form R x)).const_sub (form P x)).neg).div_const 2
      refine this.congr_deriv ?_
      ring
    refine a.exp.congr_deriv ?_
    ring
  have main := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := orth n) (F := fun t x => glow (P - t • R) x) (F' := fun t x => form R x / 2 * glow (P - t • R) x) (x₀ := s) (s := Metric.ball s η)
    (bound := fun x => girth R / 2 * ((1 + 4 / (ε / 2)) * Real.exp (-(ε / 2 / 4) * sqs x))) (Metric.ball_mem_nhds s η0)
    (Eventually.of_forall fun t => (glow_cont _).aestronglyMeasurable) int0 (((form_cont R).div_const 2).mul (glow_cont _)).aestronglyMeasurable
    (Eventually.of_forall fun x t ht => by
      have a := glow_tame (by positivity : 0 < ε / 2) (low t ht) x
      have b := sqs_nonneg x
      have c := (glow_pos (P - t • R) x).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg c, abs_div, abs_two]
      calc |form R x| / 2 * glow (P - t • R) x ≤ girth R / 2 * (1 + sqs x) * glow (P - t • R) x := by
            refine mul_le_mul_of_nonneg_right ?_ c
            have := form_le R x
            nlinarith
        _ = girth R / 2 * ((1 + sqs x) * glow (P - t • R) x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity))
    (((gauss_ray (by positivity)).const_mul _).const_mul _) (Eventually.of_forall fun x t _ => der t x)
  refine main.2.congr_deriv ?_
  have st : Stout (P - s • R) := ⟨ε, e, hε⟩
  have q : (fun x => form R x / 2 * glow (P - s • R) x) = fun x => ∑ i, ∑ j, R i j / 2 * (x i * x j * glow (P - s • R) x) := funext fun x => by
    simp only [form, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [q, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (mean2_int st i j).const_mul _, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (mean2_int st i j).const_mul _, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mean2]; ring

/-- A permutation of the coordinates does not change the integral. -/
theorem mass_perm (Q : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n ≃ Fin n) : mass (Q.submatrix σ σ) = mass Q := by
  have mp := measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ) (fun _ => ray) σ
  have a := mp.integral_comp' (glow Q)
  rw [mass, mass, orth, ← a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have b (i : Fin n) : (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) x (σ i) = x i := by
    rw [MeasurableEquiv.coe_piCongrLeft]; exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) σ x i
  have c : form Q ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) x) = form (Q.submatrix σ σ) x := by
    rw [form, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [b, b, submatrix_apply]
  simp only [glow, c]

theorem mass_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ mass Q := integral_nonneg fun x => (glow_pos Q x).le
theorem mass_empty (Q : Matrix (Fin 0) (Fin 0) ℝ) : mass Q = 1 := by
  simp [mass, orth, glow, form, Measure.real]
end GaussianCenters
#print axioms GaussianCenters.by_parts
#print axioms GaussianCenters.parts_two
#print axioms GaussianCenters.parts_same
#print axioms GaussianCenters.mass_deriv
#print axioms GaussianCenters.mass_perm
