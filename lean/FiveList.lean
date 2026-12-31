import FiveWin
import FiveHerd
/-! **Prediction lists.** The matrix `C(R)`, feasible lists, and the expansion of the score of a frame found by a procedure. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm Frame0)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The conditional mean of the winning vertex, given the shared Gaussian vector. -/
def look (e : Fin (r + 1) → Ev r) (R : Mt r) (x : Ev r) : Ev r := ∫ g, win e (x + g) ∂gau (1 - R)

/-- `C(R)`: the second moment of the conditional mean of the winning vertex, given a shared Gaussian vector of covariance `R`. -/
def forecast (e : Fin (r + 1) → Ev r) (R : Mt r) : Mt r := fun a b => ∫ x, look e R x a * look e R x b ∂gau R

/-- One coordinate of the winning vertex. -/
def ballot (e : Fin (r + 1) → Ev r) (w : Ev r) (x : Ev r) : ℝ := ⟪w, win e x⟫

theorem ballot_meas (w : Ev r) : Measurable (ballot e w) := measurable_const.inner win_meas

theorem ballot_le (h : Simplex r e) (w x : Ev r) : |ballot e w x| ≤ ‖w‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [win_norm h, mul_one])

theorem win_int (h : Simplex r e) (R : Mt r) (x : Ev r) : Integrable (fun g => win e (x + g)) (gau R) :=
  Integrable.of_bound (win_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1 (Eventually.of_forall fun _ => (win_norm h _).le)

theorem look_guess (h : Simplex r e) (R : Mt r) (w x : Ev r) : ⟪w, look e R x⟫ = guess (ballot e w) R x := (integral_inner (win_int h (1 - R) x) w).symm

theorem look_norm (h : Simplex r e) (R : Mt r) (x : Ev r) : ‖look e R x‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := gau (1 - R)) (f := fun g => win e (x + g)) (C := 1) (Eventually.of_forall fun g => (win_norm h _).le)
  simpa [look] using this

theorem look_meas : Measurable (look (r := r) e R) := by
  have : StronglyMeasurable (Function.uncurry fun (x g : Ev r) => win e (x + g)) := (win_meas.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact this.integral_prod_right.measurable

theorem forecast_quad (h : Simplex r e) (R : Mt r) (w : Ev r) : w.ofLp ⬝ᵥ forecast e R *ᵥ w.ofLp = agree (ballot e w) R := by
  have c (a : Fin r) : Measurable fun x => look e R x a := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.measurable.comp look_meas
  have i (a b : Fin r) : Integrable (fun x => look e R x a * look e R x b) (gau R) := by
    refine Integrable.of_bound ((c a).mul (c b)).aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    have q (a : Fin r) : ‖look e R x a‖ ≤ 1 := (PiLp.norm_apply_le _ a).trans (look_norm h R x)
    rw [norm_mul]; exact mul_le_one₀ (q a) (norm_nonneg _) (q b)
  rw [agree_guess]
  have s (x : Ev r) : guess (ballot e w) R x ^ 2 = ∑ a, ∑ b, w a * w b * (look e R x a * look e R x b) := by
    rw [← look_guess h, sq, PiLp.inner_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp; ring
  simp_rw [s]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (i a b).const_mul _, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (i a b).const_mul _, mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, forecast]; ring

theorem forecast_herm (R : Mt r) : (forecast e R).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, forecast]
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

theorem forecast_pos (h : Simplex r e) (R : Mt r) : (forecast e R).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (forecast_herm R) fun x => ?_
  have := forecast_quad h R (toLp 2 x)
  simp only [star_trivial]
  change x ⬝ᵥ forecast e R *ᵥ x = _ at this
  rw [this]
  exact integral_nonneg fun _ => sq_nonneg _

/-- **Feasible lists** at slack `L`: the rows `v` of a frame and the pairings `z` with the winning vertex. A request
cannot predict with the help of the new random column it is about to generate. -/
structure Feasible (e : Fin (r + 1) → Ev r) (p : ℕ) (L : Mt r) (v z : ℕ → Ev r) : Prop where
  frame : gram v (Finset.range p) = 1
  predict : ∀ j < p, gram z (Finset.range (j + 1)) ≤ forecast e (gram v (Finset.range j)) + L

/-- The value of a list. -/
def tale (p : ℕ) (v z : ℕ → Ev r) : ℝ := ∑ j ∈ Finset.range p, ⟪v j, z j⟫

/-- Order of matrices from unit vectors. -/
theorem le_of_units {A B : Mt r} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : ∀ w : Ev r, ‖w‖ = 1 → w.ofLp ⬝ᵥ A *ᵥ w.ofLp ≤ w.ofLp ⬝ᵥ B *ᵥ w.ofLp) : A ≤ B := by
  rw [le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun x => ?_
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
  by_cases c : x = 0
  · simp [c]
  have p : 0 < ‖(toLp 2 x : Ev r)‖ := norm_pos_iff.mpr (by simpa using c)
  have k := h (‖(toLp 2 x : Ev r)‖⁻¹ • toLp 2 x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
  simp only [ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at k
  have q : 0 < ‖(toLp 2 x : Ev r)‖⁻¹ := inv_pos.mpr p
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left k q) q

theorem gram_herm (v : ℕ → Ev r) (K : Finset ℕ) : (gram v K).IsHermitian := (gram_pos v K).1

/-- The pairings of the left directions with the winning vertices of the rows `y`. -/
def tie (e : Fin (r + 1) → Ev r) (B : ℕ → Fin n → ℝ) (y : Fin n → Ev r) (k : ℕ) : Ev r := (√n)⁻¹ • ∑ l, B k l • win e (y l)

theorem tie_inner (B : ℕ → Fin n → ℝ) (y : Fin n → Ev r) (k : ℕ) (w : Ev r) : ⟪tie e B y k, w⟫ = (√n)⁻¹ * ∑ l, B k l * ballot e w (y l) := by
  unfold tie ballot
  rw [inner_smul_left, sum_inner]
  simp only [conj_trivial, inner_smul_left]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [real_inner_comm]

/-- **The prediction constraint for the actual pairings**, from the constraint for a Lipschitz approximation. -/
theorem tie_quad (h : Simplex r e) (n0 : 0 < n) {B : ℕ → Fin n → ℝ} (hB : Frame0 B) {j N : ℕ} (hj : j < N) {y s : Fin n → Ev r} {w : Ev r} (hw : ‖w‖ = 1) {A η : ℝ} (hη : 0 ≤ η)
    (main : ∀ c : ℕ → ℝ, ∑ k ∈ Finset.range N, c k ^ 2 ≤ 1 → ∑ l, blend B j c l * ⟪w, s l⟫ ≤ √n * A) (near : ∑ l, ‖win e (y l) - s l‖ ^ 2 ≤ n * η ^ 2) :
    w.ofLp ⬝ᵥ gram (tie e B y) (Finset.range (j + 1)) *ᵥ w.ofLp ≤ (A + η) ^ 2 := by
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  rw [gram_form]
  set S := ∑ k ∈ Finset.range (j + 1), ⟪tie e B y k, w⟫ ^ 2 with hS
  have S0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases S0.eq_or_lt with z | p
  · rw [← z]; positivity
  set c : ℕ → ℝ := fun k => if k < j + 1 then (√S)⁻¹ * ⟪tie e B y k, w⟫ else 0 with hc
  have cin : ∀ k ∈ Finset.range (j + 1), c k = (√S)⁻¹ * ⟪tie e B y k, w⟫ := fun k hk => if_pos (Finset.mem_range.mp hk)
  have rS : 0 < √S := Real.sqrt_pos.mpr p
  have c1 : ∑ k ∈ Finset.range N, c k ^ 2 ≤ 1 := by
    have : ∑ k ∈ Finset.range N, c k ^ 2 = ∑ k ∈ Finset.range (j + 1), c k ^ 2 := by
      refine (Finset.sum_subset (Finset.range_subset_range.mpr hj) fun k _ hk => ?_).symm
      have : c k = 0 := if_neg fun a => hk (Finset.mem_range.mpr a)
      rw [this]; norm_num
    rw [this, Finset.sum_congr rfl fun k hk => by rw [cin k hk, mul_pow], ← Finset.mul_sum, ← hS, inv_pow, Real.sq_sqrt S0, inv_mul_cancel₀ p.ne']
  have val : √n * √S = ∑ l, blend B j c l * ballot e w (y l) := by
    have : ∑ l, blend B j c l * ballot e w (y l) = ∑ k ∈ Finset.range (j + 1), c k * (√n * ⟪tie e B y k, w⟫) := by
      unfold blend
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [tie_inner, ← mul_assoc √(n:ℝ), mul_inv_cancel₀ (Real.sqrt_pos.mpr n1).ne', one_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, Finset.sum_congr rfl fun k hk => by rw [cin k hk, show (√S)⁻¹ * ⟪tie e B y k, w⟫ * (√n * ⟪tie e B y k, w⟫) = (√S)⁻¹ * √n * ⟪tie e B y k, w⟫ ^ 2 by ring], ← Finset.mul_sum, ← hS]
    have := Real.mul_self_sqrt S0
    field_simp
    linarith
  have w1 := weigh_diff (b := blend B j c) (b' := blend B j c) (s := fun l => ballot e w (y l)) (s' := fun l => ⟪w, s l⟫) (θ := 0) (M := √n * η) le_rfl (by positivity) (by simp) ((blend_sq hB hj c).trans c1) (fun l => (ballot_le h w _).trans_eq hw) (by
    rw [mul_pow, Real.sq_sqrt n1.le]
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) near
    unfold ballot
    rw [← inner_sub_right, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans_eq (by rw [hw, one_mul])) 2)
  have m := main c c1
  have : √n * √S ≤ √n * (A + η) := by rw [val]; linarith
  have := le_of_mul_le_mul_left this (Real.sqrt_pos.mpr n1)
  calc S = √S ^ 2 := (Real.sq_sqrt S0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2

/-- Bessel's inequality for the pairings. -/
theorem tie_bessel (h : Simplex r e) (n0 : 0 < n) {B : ℕ → Fin n → ℝ} (hB : Frame0 B) (j : ℕ) (y : Fin n → Ev r) {w : Ev r} (hw : ‖w‖ = 1) :
    w.ofLp ⬝ᵥ gram (tie e B y) (Finset.range (j + 1)) *ᵥ w.ofLp ≤ 1 := by
  have := tie_quad h n0 hB (Nat.lt_succ_self j) (y := y) (s := fun _ => 0) hw (A := 0) (η := 1) zero_le_one (fun c _ => by simp) (by simp [win_norm h])
  simpa using this

theorem sum_cs {a b : Fin n → Ev r} : |∑ l, ⟪a l, b l⟫| ≤ √(∑ l, ‖a l‖ ^ 2) * √(∑ l, ‖b l‖ ^ 2) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => abs_real_inner_le_norm _ _).trans ?_)
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **The expansion of the score**: up to three small terms it is the value of the list. -/
theorem ledger (h : Simplex r e) (n0 : 0 < n) (d0 : 0 < d) {B : ℕ → Fin n → ℝ} {N : ℕ} {v : ℕ → Ev r} {t y δ : Fin n → Ev r} (m : ℝ) {κ H η : ℝ} (κ0 : 0 ≤ κ) (H0 : 0 ≤ H) (η0 : 0 ≤ η)
    (hy : ∀ l, y l = t l + (√d • ∑ k ∈ Finset.range N, B k l • v k + δ l)) (hδ : ∑ l, ‖δ l‖ ^ 2 ≤ d * κ ^ 2)
    (hH : ∑ l, ‖√d • ∑ k ∈ Finset.range N, B k l • v k + δ l‖ ^ 2 ≤ d * H ^ 2) (hw : ∑ l, ‖win e (y l) - win e (t l)‖ ^ 2 ≤ n * η ^ 2) :
    |(√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) - m) - tale N v (tie e B y)| ≤ |(√((n:ℝ) * d))⁻¹ * ∑ l, (top e (t l) - m)| + (κ + η * H) := by
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  set u : Fin n → Ev r := fun l => √d • ∑ k ∈ Finset.range N, B k l • v k with hu
  set g : Fin n → Ev r := fun l => u l + δ l with hg
  have s (l) := top_step (e := e) (t l) (g l)
  have yg (l) : t l + g l = y l := (hy l).symm
  simp only [yg] at s
  set E := ∑ l, (⟪win e (y l), g l⟫ - (top e (y l) - top e (t l))) with hE
  have E0 : 0 ≤ E := Finset.sum_nonneg fun l _ => (s l).1
  have rd : √((n:ℝ) * d) = √n * √d := Real.sqrt_mul n1.le _
  have E1 : E ≤ √((n:ℝ) * d) * (η * H) := by
    have a : E ≤ ∑ l, ⟪win e (y l) - win e (t l), g l⟫ := Finset.sum_le_sum fun l _ => (s l).2
    have b := (le_abs_self _).trans (sum_cs (a := fun l => win e (y l) - win e (t l)) (b := g))
    have c := mul_le_mul ((Real.sqrt_le_sqrt hw).trans_eq (by rw [Real.sqrt_mul n1.le, Real.sqrt_sq η0])) ((Real.sqrt_le_sqrt hH).trans_eq (by rw [Real.sqrt_mul d1.le, Real.sqrt_sq H0])) (Real.sqrt_nonneg _) (by positivity)
    refine (a.trans (b.trans c)).trans_eq ?_
    rw [rd]; ring
  have D1 : |∑ l, ⟪win e (y l), δ l⟫| ≤ √((n:ℝ) * d) * κ := by
    refine (sum_cs (a := fun l => win e (y l)) (b := δ)).trans ((mul_le_mul le_rfl ((Real.sqrt_le_sqrt hδ).trans_eq (by rw [Real.sqrt_mul d1.le, Real.sqrt_sq κ0])) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_)
    simp only [win_norm h]
    rw [rd]; simp; ring
  have T : ∑ l, ⟪win e (y l), u l⟫ = √((n:ℝ) * d) * tale N v (tie e B y) := by
    unfold tale
    rw [Finset.mul_sum]
    have a (k) : √((n:ℝ) * d) * ⟪v k, tie e B y k⟫ = √d * ∑ l, B k l * ⟪win e (y l), v k⟫ := by
      rw [real_inner_comm, tie_inner, rd]
      have : √(n:ℝ) * (√n)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr n1).ne'
      have c (l) : ballot e (v k) (y l) = ⟪win e (y l), v k⟫ := real_inner_comm _ _
      simp only [c]
      linear_combination (√d * ∑ l, B k l * ⟪win e (y l), v k⟫) * this
    simp only [a, hu, inner_smul_right, inner_sum]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  have key : ∑ l, (top e (y l) - m) = ∑ l, (top e (t l) - m) + √((n:ℝ) * d) * tale N v (tie e B y) + ∑ l, ⟪win e (y l), δ l⟫ - E := by
    rw [← T, hE, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hg]; simp only [inner_add_right]; ring
  have R0 : 0 < √((n:ℝ) * d) := Real.sqrt_pos.mpr (by positivity)
  have e1 : (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (y l) - m) - tale N v (tie e B y) = (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (t l) - m) + (√((n:ℝ) * d))⁻¹ * (∑ l, ⟪win e (y l), δ l⟫ - E) := by
    rw [key]; field_simp; ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul, abs_of_pos (inv_pos.mpr R0), inv_mul_le_iff₀ R0]
  rw [abs_le] at D1 ⊢
  constructor <;> nlinarith [D1.1, D1.2]

/-- The change of the winners along small moves. -/
theorem win_moves (h : Simplex r e) (n0 : 0 < n) {τ : ℝ} (hτ : 0 < τ) {t y : Fin n → Ev r} {L ε₁ H : ℝ} (hL : L = (r + 1) * (2 / τ)) (H0 : 0 ≤ H) (hH : ∑ l, ‖y l - t l‖ ^ 2 ≤ d * H ^ 2) (hb : ∑ l, blur h τ (t l) ≤ n * ε₁) :
    ∑ l, ‖win e (y l) - soft h τ (t l)‖ ^ 2 ≤ n * (2 * ε₁ + 2 * (L * H * √((d:ℝ) / n)) + 2 * (L * H * √((d:ℝ) / n)) ^ 2) ∧
    ∑ l, ‖win e (y l) - win e (t l)‖ ^ 2 ≤ n * (6 * ε₁ + 4 * (L * H * √((d:ℝ) / n)) + 4 * (L * H * √((d:ℝ) / n)) ^ 2) := by
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have L0 : 0 ≤ L := by rw [hL]; positivity
  have w (l) : ‖win e (y l) - soft h τ (t l)‖ ^ 2 ≤ 2 * blur h τ (t l) + 2 * (L * ‖y l - t l‖) + 2 * (L ^ 2 * ‖y l - t l‖ ^ 2) := by
    have a := soft_near h hτ (y l)
    have b := soft_lip h hτ (y l) (t l)
    have c := (abs_le.mp (blur_lip h hτ (y l) (t l))).2
    have m := blur_mem h hτ (y l)
    rw [← hL] at b c
    have tri : ‖win e (y l) - soft h τ (t l)‖ ≤ blur h τ (y l) + L * ‖y l - t l‖ := by
      rw [← a]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (soft h τ (y l)) _).trans (add_le_add_right b _)
    have p : 0 ≤ L * ‖y l - t l‖ := by positivity
    calc _ ≤ (blur h τ (y l) + L * ‖y l - t l‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) tri 2
      _ ≤ 2 * blur h τ (y l) + 2 * (L ^ 2 * ‖y l - t l‖ ^ 2) := by nlinarith [sq_nonneg (blur h τ (y l) - L * ‖y l - t l‖), m.1, m.2]
      _ ≤ _ := by linarith
  have q : √(n:ℝ) * √((d:ℝ) / n) = √d := by rw [← Real.sqrt_mul n1.le, mul_div_cancel₀ _ n1.ne']
  have s1 : ∑ l, ‖y l - t l‖ ≤ n * (H * √((d:ℝ) / n)) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n => (1:ℝ)) fun l => ‖y l - t l‖
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    refine this.trans ((mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hH).trans_eq (by rw [Real.sqrt_mul d1, Real.sqrt_sq H0])) (Real.sqrt_nonneg _)).trans_eq ?_)
    rw [← q]
    have := Real.mul_self_sqrt n1.le
    linear_combination (H * √((d:ℝ) / n)) * this
  have s2 : ∑ l, ‖y l - t l‖ ^ 2 ≤ n * (H * √((d:ℝ) / n)) ^ 2 := by
    refine hH.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  have A : ∑ l, ‖win e (y l) - soft h τ (t l)‖ ^ 2 ≤ n * (2 * ε₁ + 2 * (L * H * √((d:ℝ) / n)) + 2 * (L * H * √((d:ℝ) / n)) ^ 2) := by
    refine (Finset.sum_le_sum fun l _ => w l).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have a1 := mul_le_mul_of_nonneg_left s1 L0
    have a2 := mul_le_mul_of_nonneg_left s2 (sq_nonneg L)
    nlinarith
  refine ⟨A, ?_⟩
  have w2 (l) : ‖win e (y l) - win e (t l)‖ ^ 2 ≤ 2 * ‖win e (y l) - soft h τ (t l)‖ ^ 2 + 2 * blur h τ (t l) := by
    have a := soft_near h hτ (t l)
    have m := blur_mem h hτ (t l)
    have tri := norm_sub_le_norm_sub_add_norm_sub (win e (y l)) (soft h τ (t l)) (win e (t l))
    rw [norm_sub_rev (soft h τ (t l)), a] at tri
    have := pow_le_pow_left₀ (norm_nonneg _) tri 2
    nlinarith [sq_nonneg (‖win e (y l) - soft h τ (t l)‖ - blur h τ (t l)), m.1, m.2]
  refine (Finset.sum_le_sum fun l _ => w2 l).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith
end GaussianCenters
