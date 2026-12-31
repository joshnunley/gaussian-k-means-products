import FiveSway
import FiveTag
/-! **The prediction constraint, uniformly over the frame and the weights.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm glue measurable_glue glue_lt glue_ge glue_law measure_glue_le)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ}

theorem l2_tri {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ x, f x ^ 2 ∂μ) ≤ √(∫ x, g x ^ 2 ∂μ) + √(∫ x, (f x - g x) ^ 2 ∂μ) := by
  have q {u : Ω → ℝ} (h : MemLp u 2 μ) : ‖h.toLp u‖ = √(∫ x, u x ^ 2 ∂μ) := by
    rw [norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h.coeFn_toLp] with x hx
    rw [hx]; simp [sq]
  have := norm_le_norm_add_norm_sub' (hf.toLp f) (hg.toLp g)
  rwa [← MemLp.toLp_sub, q hf, q hg, q (hf.sub hg)] at this

/-- One row. -/
theorem tally_one (v : ℕ → Ev r) (K : Finset ℕ) : MeasurePreserving (fun ξ => tally v K ξ (0 : Fin 1)) (noise (Fin 1) (Fin 0)) (gau (gram v K)) :=
  (measurePreserving_eval (fun _ : Fin 1 => gau (gram v K)) 0).comp (tally_law v K)

theorem gram_trace (v : ℕ → Ev r) (K : Finset ℕ) : (gram v K).trace = ∑ k ∈ K, ‖v k‖ ^ 2 := by
  unfold gram
  rw [trace_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [trace_vecMulVec, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

theorem gau_sq {R : Mt r} (hR : R.PosSemidef) : Integrable (fun x : Ev r => ‖x‖ ^ 2) (gau R) ∧ ∫ x, ‖x‖ ^ 2 ∂gau R = R.trace := by
  have i : Integrable (fun x : Ev r => ‖x‖ ^ 2) (gau R) := (IsGaussian.memLp_two_id (μ := gau R)).integrable_norm_pow (by norm_num)
  refine ⟨i, ?_⟩
  have e (x : Ev r) : ‖x‖ ^ 2 = ∑ i, ⟪(EuclideanSpace.single i 1 : Ev r), x⟫ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by rw [EuclideanSpace.inner_single_left]; simp
  have k (a : Fin r) : Integrable (fun x : Ev r => ⟪(EuclideanSpace.single a 1 : Ev r), x⟫ ^ 2) (gau R) := by
    refine i.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_) 2
    simp
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => k i, trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ray_sq (nonneg_iff_posSemidef.mpr hR)]
  simp [EuclideanSpace.single]

/-- The conditional prediction in terms of columns. -/
theorem guess_cols {φ : Ev r → ℝ} (mφ : Measurable φ) {v : ℕ → Ev r} {j N : ℕ} (hj : j ≤ N) (hv : gram v (Finset.range N) = 1) (ξ : ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    guess φ (gram v (Finset.range j)) (tally v (Finset.range j) ξ 0) = ∫ ζ, φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) ∂noise (Fin 1) (Fin 0) := by
  have p := tally_one v (Finset.Ico j N)
  rw [gram_split v hj hv] at p
  rw [guess, ← p.map_eq, integral_map p.measurable.aemeasurable (show Measurable fun g => φ (tally v (Finset.range j) ξ 0 + g) from mφ.comp (measurable_const.add measurable_id)).aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun ζ => by simp only [tally_split v hj])

/-- **The size of the prediction is Lipschitz in the frame.** -/
theorem agree_frames {φ : Ev r → ℝ} {L : ℝ} (lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (L0 : 0 ≤ L) (mφ : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1) {v w : ℕ → Ev r} {j N : ℕ} (hj : j ≤ N)
    (hv : gram v (Finset.range N) = 1) (hw : gram w (Finset.range N) = 1) :
    √(agree φ (gram v (Finset.range j))) ≤ √(agree φ (gram w (Finset.range j))) + L * √(∑ k ∈ Finset.range N, ‖v k - w k‖ ^ 2) := by
  set P := noise (Fin 1) (Fin 0) with hP
  have e (v : ℕ → Ev r) (hv : gram v (Finset.range N) = 1) : agree φ (gram v (Finset.range j)) = ∫ ξ, (∫ ζ, φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) ∂P) ^ 2 ∂P := by
    have p := tally_one v (Finset.range j)
    rw [agree_guess, ← p.map_eq, integral_map p.measurable.aemeasurable ((guess_meas mφ _).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [guess_cols mφ hj hv ξ, hP])
  have mt (v : ℕ → Ev r) : Measurable fun p : (ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) × (ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) => tally v (Finset.range N) (glue j p) 0 := (tally_one v _).measurable.comp (measurable_glue j)
  have mU (v : ℕ → Ev r) : StronglyMeasurable fun ξ => ∫ ζ, φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) ∂P := by
    have : StronglyMeasurable (Function.uncurry fun ξ ζ => φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0)) := (mφ.comp (mt v)).stronglyMeasurable
    exact this.integral_prod_right
  have bU (v : ℕ → Ev r) (ξ) : ‖∫ ζ, φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) ∂P‖ ≤ 1 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ζ => φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0)) (C := 1) (Eventually.of_forall fun g => hφ _)
    simpa using this
  have l (v : ℕ → Ev r) : MemLp (fun ξ => ∫ ζ, φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) ∂P) 2 P := MemLp.of_bound (mU v).aestronglyMeasurable 1 (Eventually.of_forall (bU v))
  rw [e v hv, e w hw]
  refine (l2_tri (l v) (l w)).trans (add_le_add_right ?_ _)
  set u : ℕ → Ev r := fun k => v k - w k with hu
  have du (ξ : ℕ → (Fin 0 → ℝ) × (Fin 1 → ℝ)) : tally v (Finset.range N) ξ 0 - tally w (Finset.range N) ξ (0 : Fin 1) = tally u (Finset.range N) ξ 0 := by
    unfold tally; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [hu, smul_sub]
  have pu := tally_one u (Finset.range N)
  have gs := gau_sq (gram_pos u (Finset.range N))
  have iu : Integrable (fun ξ => ‖tally u (Finset.range N) ξ (0 : Fin 1)‖ ^ 2) P := pu.integrable_comp_of_integrable gs.1
  have vu : ∫ ξ, ‖tally u (Finset.range N) ξ (0 : Fin 1)‖ ^ 2 ∂P = ∑ k ∈ Finset.range N, ‖v k - w k‖ ^ 2 := by
    rw [← gram_trace u, ← gs.2, ← pu.map_eq, integral_map pu.measurable.aemeasurable (by fun_prop)]
  have g : MeasurePreserving (glue j) (P.prod P) P := ⟨measurable_glue j, glue_law _ j⟩
  have ig : Integrable (fun p => ‖tally u (Finset.range N) (glue j p) (0 : Fin 1)‖ ^ 2) (P.prod P) := g.integrable_comp_of_integrable iu
  rw [← Real.sqrt_sq L0, ← Real.sqrt_mul (sq_nonneg L), ← vu]
  refine Real.sqrt_le_sqrt ?_
  have s1 (ξ) (hξ : Integrable (fun ζ => ‖tally u (Finset.range N) (glue j (ξ, ζ)) (0 : Fin 1)‖ ^ 2) P) : ((∫ ζ, φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) ∂P) - ∫ ζ, φ (tally w (Finset.range N) (glue j (ξ, ζ)) 0) ∂P) ^ 2 ≤ L ^ 2 * ∫ ζ, ‖tally u (Finset.range N) (glue j (ξ, ζ)) (0 : Fin 1)‖ ^ 2 ∂P := by
    have i (v : ℕ → Ev r) : Integrable (fun ζ => φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0)) P := Integrable.of_bound (mφ.comp ((mt v).comp measurable_prodMk_left)).aestronglyMeasurable 1 (Eventually.of_forall fun g => hφ _)
    have i2 : MemLp (fun ζ => φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) - φ (tally w (Finset.range N) (glue j (ξ, ζ)) 0)) 2 P := by
      refine MemLp.of_bound ((i v).sub (i w)).aestronglyMeasurable 2 (Eventually.of_forall fun g => ?_)
      have := (abs_sub _ _).trans (add_le_add (hφ (tally v (Finset.range N) (glue j (ξ, g)) 0)) (hφ (tally w (Finset.range N) (glue j (ξ, g)) 0)))
      rw [Real.norm_eq_abs]; linarith
    rw [← integral_sub (i v) (i w)]
    have jen := variance_nonneg (fun ζ => φ (tally v (Finset.range N) (glue j (ξ, ζ)) 0) - φ (tally w (Finset.range N) (glue j (ξ, ζ)) 0)) P
    rw [variance_eq_sub i2] at jen
    refine (sub_nonneg.mp jen).trans ?_
    rw [← integral_const_mul]
    refine integral_mono i2.integrable_sq (hξ.const_mul _) fun ζ => ?_
    simp only [Pi.pow_apply]
    rw [← du, ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (lip _ _) 2
  have val : ∫ ξ, L ^ 2 * ‖tally u (Finset.range N) ξ (0 : Fin 1)‖ ^ 2 ∂P = ∫ ξ, ∫ ζ, L ^ 2 * ‖tally u (Finset.range N) (glue j (ξ, ζ)) (0 : Fin 1)‖ ^ 2 ∂P ∂P := by
    rw [← integral_prod _ (ig.const_mul _)]
    conv_lhs => rw [← g.map_eq]
    exact integral_map (measurable_glue j).aemeasurable (by rw [g.map_eq]; exact (iu.const_mul _).aestronglyMeasurable)
  rw [← integral_const_mul, val]
  refine integral_mono_ae ((l v).sub (l w)).integrable_sq (ig.const_mul _).integral_prod_left ?_
  filter_upwards [ig.prod_right_ae] with ξ hξ
  have := s1 ξ hξ
  rwa [← integral_const_mul] at this

/-- Combinations of the columns are at most twice as long as expected. -/
def Tight (N : ℕ) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) : Prop := ∀ a : ℕ → ℝ, (∑ k ∈ Finset.range N, a k • (ξ k).2) ⬝ᵥ (∑ k ∈ Finset.range N, a k • (ξ k).2) ≤ 2 * n * ∑ k ∈ Finset.range N, a k ^ 2

theorem tight_rows {N : ℕ} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} (h : Tight N ξ) (u : ℕ → Ev r) : ∑ l, ‖tally u (Finset.range N) ξ l‖ ^ 2 ≤ 2 * n * ∑ k ∈ Finset.range N, ‖u k‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range N), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => (le_of_eq ?_).trans (h fun k => u k i)
  rw [dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (tally u (Finset.range N) ξ l) i = (∑ k ∈ Finset.range N, u k i • (ξ k).2) l := by
    simp [tally, Finset.sum_apply, mul_comm]
  rw [this, sq]

/-- A frame as a point of Euclidean space. -/
def spread {N : ℕ} (x : EuclideanSpace ℝ (Fin N × Fin r)) (k : ℕ) : Ev r := toLp 2 fun i => if h : k < N then x (⟨k, h⟩, i) else 0

def squash (N : ℕ) (v : ℕ → Ev r) : EuclideanSpace ℝ (Fin N × Fin r) := toLp 2 fun p => v p.1 p.2

theorem spread_squash {N : ℕ} (v : ℕ → Ev r) {k : ℕ} (h : k < N) : spread (squash N v) k = v k := by
  ext i; simp [spread, squash, h]

theorem spread_dist {N : ℕ} (x y : EuclideanSpace ℝ (Fin N × Fin r)) : ∑ k ∈ Finset.range N, ‖spread x k - spread y k‖ ^ 2 = ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [EuclideanSpace.real_norm_sq_eq, dif_pos this]
  exact Finset.sum_congr rfl fun i _ => by simp [spread, this]

theorem gram_congr {v w : ℕ → Ev r} {K : Finset ℕ} (h : ∀ k ∈ K, v k = w k) : gram v K = gram w K := Finset.sum_congr rfl fun k hk => by rw [h k hk]

theorem tally_congr {v w : ℕ → Ev r} {K : Finset ℕ} (h : ∀ k ∈ K, v k = w k) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) : tally v K ξ = tally w K ξ := by
  funext l; exact Finset.sum_congr rfl fun k hk => by rw [h k hk]

/-- A combination of the first left directions. -/
def blend (B : ℕ → Fin n → ℝ) (j : ℕ) (c : ℕ → ℝ) (l : Fin n) : ℝ := ∑ i ∈ Finset.range (j + 1), c i * B i l

theorem blend_sq {B : ℕ → Fin n → ℝ} (hB : Access.Exposure.Frame0 B) {j N : ℕ} (hj : j < N) (c : ℕ → ℝ) : ∑ l, blend B j c l ^ 2 ≤ ∑ i ∈ Finset.range N, c i ^ 2 := by
  have h := hB.sq_sum_le (Finset.range (j + 1)) c
  refine (le_of_eq ?_).trans (h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj) fun _ _ _ => sq_nonneg _))
  rw [dotProduct]
  exact Finset.sum_congr rfl fun l _ => by simp [blend, Finset.sum_apply, sq]

/-- The change of a weighted sum. -/
theorem weigh_diff {b b' s s' : Fin n → ℝ} {θ M : ℝ} (θ0 : 0 ≤ θ) (M0 : 0 ≤ M) (hb : ∑ l, (b l - b' l) ^ 2 ≤ θ ^ 2) (h' : ∑ l, b' l ^ 2 ≤ 1) (hs : ∀ l, |s l| ≤ 1) (hd : ∑ l, (s l - s' l) ^ 2 ≤ M ^ 2) :
    ∑ l, b l * s l ≤ ∑ l, b' l * s' l + (θ * √n + M) := by
  have e : ∑ l, b l * s l = ∑ l, b' l * s' l + (∑ l, (b l - b' l) * s l + ∑ l, b' l * (s l - s' l)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  refine add_le_add_right (add_le_add ?_ ?_) _
  · refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ((Real.sqrt_le_sqrt hb).trans_eq (Real.sqrt_sq θ0)) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) θ0)
    refine (Finset.sum_le_sum fun l _ => (show s l ^ 2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hs l))).trans (by simp)
  · refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ((mul_le_mul ((Real.sqrt_le_sqrt h').trans_eq Real.sqrt_one) ((Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq M0)) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))
end GaussianCenters
#print axioms GaussianCenters.agree_frames
