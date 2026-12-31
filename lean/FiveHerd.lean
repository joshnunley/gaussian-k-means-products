import FiveSteer
import FiveShell
import AccessEvent
/-! **The prediction constraint for all frames at once**, with exponentially small failure probability. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gv gm Frame0 exists_mesh)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ}

/-- Left directions fixed one column ahead. -/
structure Ahead (B : (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) → ℕ → Fin n → ℝ) : Prop where
  meas : ∀ k, Measurable fun ξ => B ξ k
  past : ∀ k ξ ζ, (∀ l < k, ξ l = ζ l) → B ξ k = B ζ k
  frame : ∀ ξ, Frame0 (B ξ)

theorem blend_sub (B : ℕ → Fin n → ℝ) (j : ℕ) (c c' : ℕ → ℝ) (l : Fin n) : blend B j c l - blend B j c' l = blend B j (fun k => c k - c' k) l := by
  unfold blend; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem squash_norm {N : ℕ} {v : ℕ → Ev r} (h : gram v (Finset.range N) = 1) : ‖squash N v‖ ^ 2 = r := by
  have := spread_dist (squash N v) 0
  rw [sub_zero] at this
  rw [← this, ← show (gram v (Finset.range N)).trace = r by rw [h]; simp, gram_trace]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [spread_squash v (Finset.mem_range.mp hk)]
  congr 2
  rw [sub_eq_self]
  ext i; simp [spread]

theorem steer_tail {φ : Ev r → ℝ} {L : ℝ} (lip : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (L0 : 0 ≤ L) (mφ : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1)
    {B : (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) → ℕ → Fin n → ℝ} (hB : Ahead B) (N : ℕ) {ε θ : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hθ : 0 < θ) (small : θ * (1 + 3 * L) ≤ ε) :
    (noise (Fin n) (Fin d)).real {ξ | Tight N ξ ∧ ∃ v, gram v (Finset.range N) = 1 ∧ ∃ j < N, ∃ c : ℕ → ℝ, ∑ k ∈ Finset.range N, c k ^ 2 ≤ 1 ∧
      √n * (√(agree φ (gram v (Finset.range j))) + 2 * ε) < ∑ l, blend (B ξ) j c l * φ (tally v (Finset.range N) ξ l)} ≤
      N * ((1 + 2 * √r / θ) ^ (N * r) * ((1 + 2 / θ) ^ N * (2 * Real.exp (-(ε ^ 4 / 32 * n))))) := by
  classical
  obtain ⟨S, S1, S2, S3⟩ := exists_net (E := EuclideanSpace ℝ (Fin N × Fin r)) (R := √r) (Real.sqrt_nonneg _) hθ (S := {x | gram (spread x) (Finset.range N) = 1}) fun x hx => by
    have a := squash_norm (N := N) hx
    have b : squash N (spread x) = x := by ext p; simp [squash, spread]
    rw [b] at a
    exact Real.le_sqrt_of_sq_le a.le
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at S3
  obtain ⟨F, F1, F2, F3⟩ := exists_mesh N zero_le_one hθ
  rw [mul_one] at F2
  simp only [one_pow] at F1 F3
  let bad (j : ℕ) (x : EuclideanSpace ℝ (Fin N × Fin r)) (c : ℕ → ℝ) : Set (ℕ → (Fin d → ℝ) × (Fin n → ℝ)) :=
    {ξ | √n * (√(agree φ (gram (spread x) (Finset.range j))) + ε) ≤ ∑ l, blend (B ξ) j c l * φ (tally (spread x) (Finset.range N) ξ l)}
  have tail {j : ℕ} (hj : j < N) {x} (hx : x ∈ S) {c} (hc : c ∈ F) : (noise (Fin n) (Fin d)).real (bad j x c) ≤ 2 * Real.exp (-(ε ^ 4 / 32 * n)) := by
    refine probe_tail mφ hφ hj.le (S1 x hx) (b := fun ξ => blend (B ξ) j c) ?_ (fun ξ ζ h => ?_) (fun ξ => (blend_sq (hB.frame ξ) hj c).trans (F1 c hc)) hε h1
    · refine measurable_pi_lambda _ fun l => ?_
      exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply l).comp (hB.meas i)).const_mul _
    · funext l
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hB.past i ξ ζ fun l hl => h l (hl.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))]
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have sub : {ξ | Tight N ξ ∧ ∃ v, gram v (Finset.range N) = 1 ∧ ∃ j < N, ∃ c : ℕ → ℝ, ∑ k ∈ Finset.range N, c k ^ 2 ≤ 1 ∧
      √n * (√(agree φ (gram v (Finset.range j))) + 2 * ε) < ∑ l, blend (B ξ) j c l * φ (tally v (Finset.range N) ξ l)} ⊆ ⋃ j ∈ Finset.range N, ⋃ x ∈ S, ⋃ c ∈ F, bad j x c := by
    rintro ξ ⟨ht, v, hv, j, hj, c, hc, big⟩
    obtain ⟨x, hx, dx⟩ := S2 (squash N v) (by
      change gram (spread (squash N v)) (Finset.range N) = 1
      rw [gram_congr fun k hk => spread_squash v (Finset.mem_range.mp hk), hv])
    obtain ⟨c', hc', dc⟩ := F3 c hc
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨c', hc', ?_⟩⟩⟩
    have dv : ∑ k ∈ Finset.range N, ‖v k - spread x k‖ ^ 2 ≤ θ ^ 2 := by
      have := spread_dist (squash N v) x
      rw [Finset.sum_congr rfl fun k hk => by rw [← spread_squash v (Finset.mem_range.mp hk)], this, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg dx 2
    have dv' : ∑ k ∈ Finset.range N, ‖spread x k - v k‖ ^ 2 ≤ θ ^ 2 := by simpa only [norm_sub_rev] using dv
    have a := agree_frames lip L0 mφ hφ hj.le (S1 x hx) hv
    have a' : √(∑ k ∈ Finset.range N, ‖spread x k - v k‖ ^ 2) ≤ θ := (Real.sqrt_le_sqrt dv').trans_eq (Real.sqrt_sq hθ.le)
    have w := weigh_diff (b := blend (B ξ) j c) (b' := blend (B ξ) j c') (s := fun l => φ (tally v (Finset.range N) ξ l)) (s' := fun l => φ (tally (spread x) (Finset.range N) ξ l)) (M := L * (√2 * √n * θ)) hθ.le (by positivity)
      (by simp only [blend_sub]; exact (blend_sq (hB.frame ξ) hj _).trans dc) ((blend_sq (hB.frame ξ) hj c').trans (F1 c' hc')) (fun l => hφ _) (by
        have t := tight_rows ht fun k => v k - spread x k
        have e : (L * (√2 * √n * θ)) ^ 2 = L ^ 2 * (2 * n * θ ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt n0]
        rw [e]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (t.trans (mul_le_mul_of_nonneg_left dv (by positivity))) (sq_nonneg L))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have q : tally (fun k => v k - spread x k) (Finset.range N) ξ l = tally v (Finset.range N) ξ l - tally (spread x) (Finset.range N) ξ l := by
          unfold tally; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [smul_sub]
        rw [q, ← sq_abs, ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (lip _ _) 2)
    have s2 : √2 ≤ (2:ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have k1 : L * (√2 * √n * θ) ≤ √n * (2 * L * θ) := by
      have := mul_le_mul_of_nonneg_right s2 (show 0 ≤ L * (√n * θ) by positivity)
      linarith
    have k2 : √n * √(agree φ (gram (spread x) (Finset.range j))) ≤ √n * (√(agree φ (gram v (Finset.range j))) + L * θ) :=
      mul_le_mul_of_nonneg_left (a.trans (add_le_add_right (mul_le_mul_of_nonneg_left a' L0) _)) (Real.sqrt_nonneg _)
    have k3 : √n * (θ * (1 + 3 * L)) ≤ √n * ε := mul_le_mul_of_nonneg_left small (Real.sqrt_nonneg _)
    change √n * (√(agree φ (gram (spread x) (Finset.range j))) + ε) ≤ _
    nlinarith
  refine (measureReal_mono sub (h₂ := measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j hj => (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x hx => (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun c hc => tail (Finset.mem_range.mp hj) hx hc))).trans ?_))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  refine mul_le_mul_of_nonneg_left (mul_le_mul S3 (mul_le_mul_of_nonneg_right F2 (by positivity)) (by positivity) (by positivity)) (Nat.cast_nonneg _)

/-- Combinations of columns are short with high probability. -/
theorem loose_tail (N : ℕ) : (noise (Fin n) (Fin d)).real {ξ | ¬Tight N ξ} ≤ 33 ^ N * Real.exp (-(n * Access.Exposure.rate (5 / 4))) := by
  have h := Access.Exposure.bad_col (n := n) (d := d) N (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun ξ hξ => ?_).trans (h.trans_eq (by norm_num)))
  intro all
  refine hξ fun a => (all a).trans ?_
  have : 0 ≤ ∑ k ∈ Finset.range N, a k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg n0 this]
end GaussianCenters
#print axioms GaussianCenters.steer_tail
