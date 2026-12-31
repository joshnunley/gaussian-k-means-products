import FiveClay
import FiveScout
import FivePair
/-! **A plan which follows a list.** The left directions found by the plan are close to independent ideal rows. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise nrm stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type*} [MeasurableSpace Y]

/-- **Gram and Schmidt** applied to nearly orthonormal vectors changes them little. -/
theorem settle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {y u b : ℕ → E} {η : ℝ} (hη : 0 ≤ η) (small : (8 * p + 8 : ℝ) ^ p * η ≤ 1 / 2)
    (hb : ∀ j < p, b j = ‖y j - ∑ i ∈ Finset.range j, ⟪b i, y j⟫ • b i‖⁻¹ • (y j - ∑ i ∈ Finset.range j, ⟪b i, y j⟫ • b i))
    (hu : ∀ i < p, ∀ j < p, |⟪u i, u j⟫ - if i = j then 1 else 0| ≤ η) (hy : ∀ j < p, (∀ i < j, b i ≠ 0) → ‖y j - u j‖ ≤ η) :
    ∀ j < p, b j ≠ 0 ∧ ‖b j - u j‖ ≤ (8 * p + 8 : ℝ) ^ (j + 1) * η := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  set G : ℝ := 8 * p + 8 with hG
  have G1 : 1 ≤ G := by have : (0:ℝ) ≤ p := Nat.cast_nonneg p; linarith
  have b1 (i) (hi : i < p) : ‖b i‖ ≤ 1 := by
    rw [hb i hi, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have pw : G ^ (j + 1) * η ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 hj) hη).trans small
  have ge1 : 1 ≤ G ^ j := one_le_pow₀ G1
  have e1 : η ≤ 1 / 2 := by
    refine le_trans ?_ pw
    exact le_mul_of_one_le_left hη (one_le_pow₀ G1)
  have uu : |‖u j‖ ^ 2 - 1| ≤ η := by have := hu j hj j hj; rwa [if_pos rfl, real_inner_self_eq_norm_sq] at this
  obtain ⟨u1, u2⟩ := abs_le.mp uu
  have un := norm_nonneg (u j)
  have u3 : |‖u j‖ - 1| ≤ η := by
    rw [abs_le]; constructor <;> nlinarith
  have u4 : ‖u j‖ ≤ 2 := by have := (abs_le.mp u3).2; linarith
  have y1 := hy j hj fun i hi => (ih i hi (hi.trans hj)).1
  set x := y j - ∑ i ∈ Finset.range j, ⟪b i, y j⟫ • b i with hx
  have t (i) (hi : i ∈ Finset.range j) : ‖⟪b i, y j⟫ • b i‖ ≤ 2 * η + 2 * (G ^ j * η) := by
    have hi' := Finset.mem_range.mp hi
    have hip := hi'.trans hj
    have a1 : ⟪b i, y j⟫ = ⟪b i, y j - u j⟫ + ⟪b i - u i, u j⟫ + ⟪u i, u j⟫ := by simp only [inner_sub_right, inner_sub_left]; ring
    have a2 : |⟪b i, y j - u j⟫| ≤ η := (abs_real_inner_le_norm _ _).trans ((mul_le_mul (b1 i hip) y1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have a3 : |⟪b i - u i, u j⟫| ≤ G ^ j * η * 2 := (abs_real_inner_le_norm _ _).trans (mul_le_mul ((ih i hi' hip).2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ G1 hi') hη)) u4 un (by positivity))
    have a4 : |⟪u i, u j⟫| ≤ η := by have := hu i hip j hj; rwa [if_neg hi'.ne, sub_zero] at this
    have a5 : |⟪b i, y j⟫| ≤ η + G ^ j * η * 2 + η := by rw [a1]; exact (abs_add_three _ _ _).trans (add_le_add (add_le_add a2 a3) a4)
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (b1 i hip)).trans (a5.trans (le_of_eq (by ring)))
  have x1 : ‖x - u j‖ ≤ η + p * (2 * η + 2 * (G ^ j * η)) := by
    have : x - u j = (y j - u j) - ∑ i ∈ Finset.range j, ⟪b i, y j⟫ • b i := by rw [hx]; abel
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add y1 ((norm_sum_le_of_le _ t).trans ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)
  have key : 2 * (η + p * (2 * η + 2 * (G ^ j * η))) + η ≤ G ^ (j + 1) * η := by
    have k1 : η ≤ G ^ j * η := le_mul_of_one_le_left hη ge1
    have p0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
    have k2 := mul_le_mul_of_nonneg_left k1 p0
    rw [pow_succ, hG]
    rw [hG] at k1 k2
    nlinarith
  have x2 : |‖x‖ - 1| ≤ η + p * (2 * η + 2 * (G ^ j * η)) + η := by
    have := abs_norm_sub_norm_le x (u j)
    calc |‖x‖ - 1| = |(‖x‖ - ‖u j‖) + (‖u j‖ - 1)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (this.trans x1) u3)
  have x0 : 0 < ‖x‖ := by
    have := (abs_le.mp x2).1
    have q : 0 ≤ (p:ℝ) * (2 * η + 2 * (G ^ j * η)) := by positivity
    linarith
  have hbj : b j = ‖x‖⁻¹ • x := hb j hj
  refine ⟨by rw [hbj]; exact smul_ne_zero (inv_ne_zero x0.ne') (norm_pos_iff.mp x0), ?_⟩
  have z : ‖b j - x‖ = |‖x‖ - 1| := by
    have : b j - x = ((1 - ‖x‖) * ‖x‖⁻¹) • x := by rw [hbj, sub_mul, one_mul, mul_inv_cancel₀ x0.ne', sub_smul, one_smul]
    rw [this, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc, inv_mul_cancel₀ x0.ne', mul_one, Real.norm_eq_abs, abs_sub_comm]
  calc ‖b j - u j‖ = ‖(b j - x) + (x - u j)‖ := by congr 1; abel
    _ ≤ (η + p * (2 * η + 2 * (G ^ j * η)) + η) + (η + p * (2 * η + 2 * (G ^ j * η))) := (norm_add_le _ _).trans (add_le_add (z.le.trans x2) x1)
    _ ≤ _ := by linarith

/-- The Euclidean length of a column. -/
def mag (x : Fin n → ℝ) : ℝ := ‖toLp 2 x‖

theorem mag_sq (x : Fin n → ℝ) : mag x ^ 2 = ∑ l, x l ^ 2 := EuclideanSpace.real_norm_sq_eq _
theorem mag_nonneg (x : Fin n → ℝ) : 0 ≤ mag x := norm_nonneg _
theorem dot_inner (x y : Fin n → ℝ) : x ⬝ᵥ y = ⟪toLp 2 x, toLp 2 y⟫ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem dot_mag (x y : Fin n → ℝ) : |x ⬝ᵥ y| ≤ mag x * mag y := by rw [dot_inner]; exact abs_real_inner_le_norm _ _
theorem mag_add (x y : Fin n → ℝ) : mag (x + y) ≤ mag x + mag y := norm_add_le (toLp 2 x) (toLp 2 y)
theorem mag_sub (x y : Fin n → ℝ) : mag (x - y) ≤ mag x + mag y := norm_sub_le (toLp 2 x) (toLp 2 y)
theorem mag_smul (c : ℝ) (x : Fin n → ℝ) : mag (c • x) = |c| * mag x := norm_smul c (toLp 2 x)
theorem mag_dot (x : Fin n → ℝ) : x ⬝ᵥ x = mag x ^ 2 := by rw [dot_inner, real_inner_self_eq_norm_sq]; rfl
theorem mag_le {x : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∑ l, x l ^ 2 ≤ a ^ 2) : mag x ≤ a := by rw [← mag_sq] at h; exact (pow_le_pow_iff_left₀ (mag_nonneg x) ha two_ne_zero).mp h
theorem mag_mono {x y : Fin n → ℝ} (h : ∀ l, |x l| ≤ |y l|) : mag x ≤ mag y := mag_le (mag_nonneg y) (by rw [mag_sq]; exact Finset.sum_le_sum fun l _ => sq_le_sq.mpr (h l))
theorem mag_sum {ι : Type*} (I : Finset ι) (f : ι → Fin n → ℝ) : mag (∑ i ∈ I, f i) ≤ ∑ i ∈ I, mag (f i) := by
  unfold mag; rw [toLp_sum]; exact norm_sum_le _ _

theorem nrm_lp (x : Fin n → ℝ) : toLp 2 (nrm x) = ‖toLp 2 x‖⁻¹ • toLp 2 x := by
  unfold nrm; rw [mag_dot, Real.sqrt_sq (mag_nonneg x)]; rfl

section die
variable {ψ : ℕ → Ev r → Ev r} (v z c : ℕ → Ev r) (s : ℕ → ℝ) {w : Y → Ev r} {N : Y → ℕ → ℝ} {ν : Measure Y} {L : Mt r} {B Λ : ℝ}

/-- The Lipschitz constant of a variable. -/
def grip (v z c : ℕ → Ev r) (Λ : ℝ) (j : ℕ) : ℝ := ‖c j‖ * (1 + amp z c j) * ((j + 1) * (Λ * ∑ k ∈ Finset.range j, ‖v k‖))

theorem grip_nonneg (Λ0 : 0 ≤ Λ) (j : ℕ) : 0 ≤ grip v z c Λ j := by
  have := amp_nonneg z c j
  have : 0 ≤ ∑ k ∈ Finset.range j, ‖v k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold grip; positivity

theorem die_lip (Λ0 : 0 ≤ Λ) (hψ : ∀ j x y, ‖ψ j x - ψ j y‖ ≤ Λ * ‖x - y‖) (j : ℕ) (y : Y) (x x' : ℕ → ℝ) :
    |die ψ v z c s w N j y x - die ψ v z c s w N j y x'| ≤ grip v z c Λ j * ∑ k ∈ Finset.range j, |x k - x' k| := by
  refine (told_stray ψ ψ v z c s w N j y x x').2.trans ?_
  have a := amp_nonneg z c j
  unfold grip
  rw [mul_assoc (‖c j‖ * (1 + amp z c j)) ((j + 1) * (Λ * ∑ k ∈ Finset.range j, ‖v k‖))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set S := ∑ k ∈ Finset.range j, |x k - x' k| with hS
  set V := ∑ k ∈ Finset.range j, ‖v k‖ with hV
  have b (i) (hi : i ∈ Finset.range (j + 1)) : ‖ψ i (head v i x) - ψ i (head v i x')‖ ≤ Λ * V * S := by
    refine (hψ i _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ Λ0
    have e1 : head v i x - head v i x' = ∑ k ∈ Finset.range i, (x k - x' k) • v k := by unfold head; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => (sub_smul _ _ _).symm
    rw [e1]
    refine (norm_sum_le _ _).trans ?_
    have sub : Finset.range i ⊆ Finset.range j := Finset.range_subset_range.mpr (by have := Finset.mem_range.mp hi; omega)
    refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => norm_nonneg _).trans ?_
    rw [hV, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => |x k - x' k|) (fun _ _ => abs_nonneg _) hk) (norm_nonneg _)
  refine (Finset.sum_le_sum b).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

theorem told_meas (hw : Seeds ν w N L B) (hψ : ∀ j, Measurable (ψ j)) (j : ℕ) : Measurable (fun q : Y × (ℕ → ℝ) => told ψ v z c s w N j q.1 q.2) ∧ Measurable fun q : Y × (ℕ → ℝ) => die ψ v z c s w N j q.1 q.2 := by
  have hm (j) : Measurable fun q : Y × (ℕ → ℝ) => head v j q.2 := Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp measurable_snd).smul_const _
  have st (j) (h : Measurable fun q : Y × (ℕ → ℝ) => told ψ v z c s w N j q.1 q.2) : Measurable fun q : Y × (ℕ → ℝ) => die ψ v z c s w N j q.1 q.2 :=
    (measurable_const.inner ((((hψ j).comp (hm j)).add (hw.mw.comp measurable_fst)).sub h)).add (((hw.mN j).comp measurable_fst).const_mul _)
  have t : Measurable fun q : Y × (ℕ → ℝ) => told ψ v z c s w N j q.1 q.2 := by
    induction j with
    | zero => exact measurable_const
    | succ j ih => exact ih.add ((st j ih).smul_const _)
  exact ⟨t, st j t⟩

/-- The plan which imitates the ideal rows. -/
def guide (ψ : ℕ → Ev r → Ev r) (v z c : ℕ → Ev r) (s : ℕ → ℝ) (w : Y → Ev r) (N : Y → ℕ → ℝ) (hm : ∀ j, Measurable fun q : Y × (ℕ → ℝ) => die ψ v z c s w N j q.1 q.2) (n : ℕ) : Plan (Fin n → Y) n where
  req j q l := (√(n:ℝ))⁻¹ * die ψ v z c s w N j (q.1 l) fun k => q.2 k l
  meas j := by
    refine measurable_pi_iff.2 fun l => ?_
    have a : Measurable fun q : (Fin n → Y) × (ℕ → Fin n → ℝ) => q.1 l := (measurable_pi_apply l).comp measurable_fst
    have b : Measurable fun q : (Fin n → Y) × (ℕ → Fin n → ℝ) => fun k => q.2 k l := measurable_pi_iff.2 fun k => (measurable_pi_apply l).comp ((measurable_pi_apply k).comp measurable_snd)
    exact Measurable.const_mul ((hm j).comp (a.prodMk b)) _
end die

section run
variable {ψ : ℕ → Ev r → Ev r} {v z c : ℕ → Ev r} {s : ℕ → ℝ} {w : Y → Ev r} {N : Y → ℕ → ℝ} {Λ : ℝ}
variable (hm : ∀ j, Measurable fun q : Y × (ℕ → ℝ) => die ψ v z c s w N j q.1 q.2) (ω : Fin n → Y) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))

/-- The ideal rows as unit vectors. -/
def wish (ψ : ℕ → Ev r → Ev r) (v z c : ℕ → Ev r) (s : ℕ → ℝ) (w : Y → Ev r) (N : Y → ℕ → ℝ) (ω : Fin n → Y) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (j : ℕ) (l : Fin n) : ℝ :=
  (√(n:ℝ))⁻¹ * die ψ v z c s w N j (ω l) fun k => (ξ k).2 l

/-- The part of a fresh column which was removed. -/
def comb (q : ℕ → Expose.Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (k : ℕ) : Fin n → ℝ := ∑ i ∈ Finset.range (k + 1), (Expose.lft q ξ i ⬝ᵥ (ξ k).2) • Expose.lft q ξ i

theorem img_split (q : ℕ → Expose.Query (Fin n) (Fin d)) (k : ℕ) (h : Expose.rgt q ξ k ≠ 0) : Expose.img q ξ k = Expose.len q ξ k • Expose.lft q ξ k + ((ξ k).2 - comb q ξ k) := by
  rw [Expose.img_eq, (Expose.rgt_unit q ξ k).resolve_left h, one_smul]; rfl

theorem lft_mag (q : ℕ → Expose.Query (Fin n) (Fin d)) (k : ℕ) (h : Expose.lft q ξ k ≠ 0) : mag (Expose.lft q ξ k) = 1 := by
  have := (Expose.lft_unit q ξ k).resolve_left h
  rw [mag_dot] at this
  exact (pow_eq_one_iff_of_nonneg (mag_nonneg _) two_ne_zero).mp this

/-- The right direction exists when the answer is not zero. -/
theorem rgt_exists (q : ℕ → Expose.Query (Fin n) (Fin d)) (k : ℕ) (h : 0 < Expose.len q ξ k) : Expose.rgt q ξ k ≠ 0 := by
  intro z
  have a : (q k).fresh (Expose.sim q ξ k) (ξ k).1 = Expose.len q ξ k • Expose.rgt q ξ k := (q k).fresh_eq (Expose.valid_sim q ξ k) (Expose.closed_sim q ξ k) (ξ k).1
  rw [z, smul_zero] at a
  have b : Expose.len q ξ k = √((q k).fresh (Expose.sim q ξ k) (ξ k).1 ⬝ᵥ (q k).fresh (Expose.sim q ξ k) (ξ k).1) := rfl
  rw [a] at b
  simp at b
  linarith

/-- **The plan stays on course.** -/
theorem steady (n0 : 0 < n) (d0 : 0 < d) (Λ0 : 0 ≤ Λ) (hψ : ∀ j x y, ‖ψ j x - ψ j y‖ ≤ Λ * ‖x - y‖) {τ η : ℝ} (τ1 : τ < 1) (hη : 0 ≤ η) (small : (8 * p + 8 : ℝ) ^ p * η ≤ 1 / 2)
    (g1 : ∀ k < p, Expose.lft ((guide ψ v z c s w N hm n).query d ω) ξ k ≠ 0 → |Expose.len ((guide ψ v z c s w N hm n).query d ω) ξ k - √d| ≤ τ * √d)
    (g2 : ∀ k < p, mag (comb ((guide ψ v z c s w N hm n).query d ω) ξ k) ≤ 7 * √d)
    (g3 : ∀ i < p, ∀ j < p, |wish ψ v z c s w N ω ξ i ⬝ᵥ wish ψ v z c s w N ω ξ j - if i = j then 1 else 0| ≤ η)
    (g4 : ∀ j < p, grip v z c Λ j * (p * (9 * √((d:ℝ) / n))) ≤ η) :
    ∀ j < p, Expose.rgt ((guide ψ v z c s w N hm n).query d ω) ξ j ≠ 0 ∧ Expose.lft ((guide ψ v z c s w N hm n).query d ω) ξ j ≠ 0 ∧ mag (Expose.lft ((guide ψ v z c s w N hm n).query d ω) ξ j - wish ψ v z c s w N ω ξ j) ≤ (8 * p + 8 : ℝ) ^ p * η ∧
      mag (Expose.img ((guide ψ v z c s w N hm n).query d ω) ξ j - (ξ j).2) ≤ 9 * √d := by
  set g := guide ψ v z c s w N hm n with hg
  set q := g.query d ω with hq
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < √d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr d0)
  have R (k) (hk : k < p) (h : Expose.lft q ξ k ≠ 0) : Expose.rgt q ξ k ≠ 0 := by
    refine rgt_exists ξ q k ?_
    have := (abs_le.mp (g1 k hk h)).1
    nlinarith
  have I (k) (hk : k < p) (h : Expose.lft q ξ k ≠ 0) : mag (Expose.img q ξ k - (ξ k).2) ≤ 9 * √d := by
    have e1 : Expose.img q ξ k - (ξ k).2 = Expose.len q ξ k • Expose.lft q ξ k - comb q ξ k := by rw [img_split ξ q k (R k hk h)]; abel
    rw [e1]
    refine (mag_sub _ _).trans ?_
    rw [mag_smul, lft_mag ξ q k h, mul_one, abs_of_nonneg (Expose.len_nonneg q ξ k)]
    have := (abs_le.mp (g1 k hk h)).2
    have := g2 k hk
    nlinarith
  let y : ℕ → Fin n → ℝ := fun j l => (√(n:ℝ))⁻¹ * die ψ v z c s w N j (ω l) fun k => Expose.img q ξ k l
  have ly (j) : Expose.lft q ξ j = nrm ((1 - (Expose.sim q ξ j).1) *ᵥ y j) := by
    have a := g.past_fill ω ξ j j le_rfl 0
    have h0 : Access.Exposure.fill (Expose.sim q ξ j) 0 = (Expose.sim q ξ j).2.2 := by simp [Access.Exposure.fill]
    rw [← hq, h0] at a
    change nrm ((1 - (Expose.sim q ξ j).1) *ᵥ g.req j (ω, (g.past ω (Expose.sim q ξ j).2.2 j).2.2)) = _
    rw [a]
    congr 2
    funext l
    change (√(n:ℝ))⁻¹ * _ = (√(n:ℝ))⁻¹ * _
    congr 1
    exact die_congr ψ v z c s w N rfl (fun i hi => by simp [keep, hi]) fun _ _ => rfl
  have gs := settle (p := p) (y := fun j => toLp 2 (y j)) (u := fun j => toLp 2 (wish ψ v z c s w N ω ξ j)) (b := fun j => toLp 2 (Expose.lft q ξ j)) hη small (fun j _ => by
      have a : toLp 2 (y j) - ∑ i ∈ Finset.range j, ⟪toLp 2 (Expose.lft q ξ i), toLp 2 (y j)⟫ • toLp 2 (Expose.lft q ξ i) = toLp 2 ((1 - (Expose.sim q ξ j).1) *ᵥ y j) := by
        rw [sub_mulVec, one_mulVec, Expose.sim_A, sum_mulVec, toLp_sub, toLp_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [vecMulVec_mulVec, op_smul_eq_smul, dot_inner]; rfl
      rw [a]
      change toLp 2 (Expose.lft q ξ j) = _
      rw [ly, nrm_lp]) (fun i hi j hj => by
      have := g3 i hi j hj
      rwa [dot_inner] at this) (fun j hj hh => by
      have h' (i) (hi : i < j) : Expose.lft q ξ i ≠ 0 := fun z => hh i hi (by simp [z])
      change mag (y j - wish ψ v z c s w N ω ξ j) ≤ η
      refine le_trans ?_ (g4 j hj)
      have G0 := grip_nonneg v z c Λ0 j
      have b1 : mag (y j - wish ψ v z c s w N ω ξ j) ≤ mag (((√(n:ℝ))⁻¹ * grip v z c Λ j) • ∑ k ∈ Finset.range j, fun l => |Expose.img q ξ k l - (ξ k).2 l|) := by
        refine mag_mono fun l => ?_
        have := die_lip v z c s (w := w) (N := N) Λ0 hψ j (ω l) (fun k => Expose.img q ξ k l) fun k => (ξ k).2 l
        change |(√(n:ℝ))⁻¹ * _ - (√(n:ℝ))⁻¹ * _| ≤ _
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (√(n:ℝ))⁻¹)]
        refine le_trans (mul_le_mul_of_nonneg_left this (by positivity)) ((le_abs_self _).trans_eq' ?_)
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; ring
      refine b1.trans ?_
      rw [mag_smul, abs_of_nonneg (by positivity)]
      have b2 : mag (∑ k ∈ Finset.range j, fun l => |Expose.img q ξ k l - (ξ k).2 l|) ≤ p * (9 * √d) := by
        refine (mag_sum _ _).trans ((Finset.sum_le_sum (g := fun _ => 9 * √(d:ℝ)) fun k hk => ?_).trans ?_)
        · have hk' := Finset.mem_range.mp hk
          exact (mag_mono fun l => by rw [abs_abs]; rfl).trans (I k (hk'.trans hj) (h' k hk'))
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (by positivity)
      refine (mul_le_mul_of_nonneg_left b2 (by positivity)).trans (le_of_eq ?_)
      rw [Real.sqrt_div (Nat.cast_nonneg d)]; ring)
  intro j hj
  obtain ⟨a, b⟩ := gs j hj
  have a' : Expose.lft q ξ j ≠ 0 := fun z => a (by simp [z])
  refine ⟨R j hj a', a', le_trans b ?_, I j hj a'⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by have : (0:ℝ) ≤ p := Nat.cast_nonneg p
                                                          linarith) hj) hη
end run
end GaussianCenters
#print axioms GaussianCenters.steady
