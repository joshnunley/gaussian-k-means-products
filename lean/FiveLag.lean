import FiveProbe
import FiveSpare
import FiveStein
/-! **The strict gap** (Lemma 6) for lists: adding predictions along the frame on a short prefix. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The prefix of a sum with an indicator. -/
theorem sum_prefix {i j : ℕ} {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) : ∑ k ∈ Finset.range i, (if k < j then a k else 0) ≤ ∑ k ∈ Finset.range j, a k := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) fun k _ _ => ha k

theorem sum_prefix_eq {p j : ℕ} (h : j ≤ p) (a : ℕ → ℝ) : ∑ k ∈ Finset.range p, (if k < j then a k else 0) = ∑ k ∈ Finset.range j, a k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

/-- The list with more prediction on a prefix. -/
def boost (v z : ℕ → Ev r) (j : ℕ) (q : ℝ) (k : ℕ) : Ev r := z k + (if k < j then q else 0) • v k

/-- The extra prediction. -/
def extra (v z : ℕ → Ev r) (j : ℕ) (c g : ℝ) : Mt r := ((c ^ 2 + c) * g ^ 2) • gram v (Finset.range j) + c • gram z (Finset.range j)

theorem extra_pos (v z : ℕ → Ev r) (j : ℕ) {c g : ℝ} (hc : 0 ≤ c) : (extra v z j c g).PosSemidef :=
  ((gram_pos v _).smul (by positivity)).add ((gram_pos z _).smul hc)

theorem boost_gram (v z : ℕ → Ev r) (j i : ℕ) {c g : ℝ} (hc : 0 ≤ c) : gram (boost v z j (c * g)) (Finset.range i) ≤ gram z (Finset.range i) + extra v z j c g := by
  refine le_of_quad (gram_herm _ _) ((gram_herm _ _).add (extra_pos v z j hc).1) fun w => ?_
  have a (u : ℕ → Ev r) (K : Finset ℕ) : quad w (gram u K) = ∑ k ∈ K, ⟪u k, w⟫ ^ 2 := gram_form u K w
  have s (x : ℝ) (A : Mt r) : quad w (x • A) = x * quad w A := by simp [quad, smul_mulVec]
  rw [quad_add, extra, quad_add, s, s, a, a, a, a, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have b : ∑ k ∈ Finset.range i, ⟪boost v z j (c * g) k, w⟫ ^ 2 ≤ ∑ k ∈ Finset.range i, (⟪z k, w⟫ ^ 2 + (if k < j then (c ^ 2 + c) * g ^ 2 * ⟪v k, w⟫ ^ 2 + c * ⟪z k, w⟫ ^ 2 else 0)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [boost, inner_add_left, inner_smul_left]
    simp only [conj_trivial]
    split_ifs with hk
    · nlinarith [mul_nonneg hc (sq_nonneg (⟪z k, w⟫ - g * ⟪v k, w⟫))]
    · simp
  refine b.trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add_right (sum_prefix fun k => by positivity) _

theorem boost_tale {v z : ℕ → Ev r} {p j : ℕ} (hj : j ≤ p) (q : ℝ) : tale p v (boost v z j q) = tale p v z + q * trace (gram v (Finset.range j)) := by
  rw [gram_trace, Finset.mul_sum, ← sum_prefix_eq hj, tale, tale, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [boost, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
  split_ifs <;> ring

/-- **Lemma 6 for lists.** If profiles near the width start below `B₀`, a feasible list loses a fixed amount. -/
theorem list_gap (h : Simplex r e) {B₀ c g t : ℝ} (hB : 0 < B₀) (hc : 0 < c) (hg : 0 < g) (ht : 0 < t) (t1 : t < 1) (cg : √r * B₀ * (1 + c) * g = 1)
    (K : clue e (t • 1) ≤ r * g ^ 2 * t) (good : ∀ δ > 0, ∃ b, Good b ∧ energy (chi e) b ≤ width (chi e) + δ ∧ b 0 ≤ B₀) {L : Mt r} (hL : L.PosSemidef)
    {p : ℕ} {v z : ℕ → Ev r} (f : Feasible e p L v z) :
    tale p v z ≤ crown e - √r * B₀ / 2 * c ^ 2 * g ^ 2 * t + √r * B₀ / 2 * (1 + c) * trace L := by
  classical
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast h.pos
  have r0 : (0:ℝ) < r := by linarith
  have ex : ∃ j, t ≤ trace (gram v (Finset.range j)) := ⟨p, by rw [f.frame, trace_one, Fintype.card_fin]; linarith⟩
  obtain ⟨j, hj⟩ : ∃ j, Nat.find ex = j + 1 := Nat.exists_eq_succ_of_ne_zero fun z0 => by
    have := Nat.find_spec ex
    rw [z0, gram_trace] at this
    simp at this; linarith
  have T1 : t ≤ trace (gram v (Finset.range (j + 1))) := by have := Nat.find_spec ex; rwa [hj] at this
  have T0 : trace (gram v (Finset.range j)) < t := not_le.mp (Nat.find_min ex (by omega))
  have jp : j + 1 ≤ p := by rw [← hj]; exact Nat.find_min' ex (by rw [f.frame, trace_one, Fintype.card_fin]; linarith)
  set T := trace (gram v (Finset.range (j + 1))) with hT
  have g0 : 0 ≤ gram v (Finset.range j) := (gram_pos v _).nonneg
  have S : trace (gram z (Finset.range (j + 1))) ≤ g ^ 2 * T + trace L := by
    have a := trace_nonneg' (sub_nonneg.mpr (f.predict j jp))
    rw [trace_sub, trace_add] at a
    have b := small_trace h g0 (T0.trans t1)
    rw [clue_zero h, sub_zero] at b
    have d := clue_mono h (trace_nonneg' g0) T0.le t1.le
    have k : clue e (trace (gram v (Finset.range j)) • 1) / r ≤ g ^ 2 * t := by rw [div_le_iff₀ r0]; linarith
    have m : g ^ 2 * t ≤ g ^ 2 * T := mul_le_mul_of_nonneg_left T1 (sq_nonneg _)
    have q : trace (forecast e (gram v (Finset.range j))) = clue e (gram v (Finset.range j)) := rfl
    linarith
  have f' : Feasible e p (L + extra v z (j + 1) c g) v (boost v z (j + 1) (c * g)) := by
    refine ⟨f.frame, fun i hi => (boost_gram v z (j + 1) (i + 1) hc.le).trans ?_⟩
    rw [← add_assoc]
    exact add_le_add_left (f.predict i hi) _
  have hL' := hL.add (extra_pos v z (j + 1) (g := g) hc.le)
  have trE : trace (L + extra v z (j + 1) c g) = trace L + ((c ^ 2 + c) * g ^ 2 * T + c * trace (gram z (Finset.range (j + 1)))) := by
    rw [trace_add, extra, trace_add, trace_smul, trace_smul]; rfl
  have L0 := trace_nonneg' hL.nonneg
  set A := √r * B₀ / 2 with hA
  have A0 : 0 < A := by positivity
  have bound : trace (L + extra v z (j + 1) c g) ≤ (1 + c) * trace L + (c ^ 2 + 2 * c) * g ^ 2 * T := by rw [trE]; nlinarith [mul_le_mul_of_nonneg_left S hc.le]
  have key : tale p v z ≤ crown e + A * ((1 + c) * trace L + (c ^ 2 + 2 * c) * g ^ 2 * T) - c * g * T := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb, eb, b0⟩ := good (ε / √r) (by positivity)
    have P := probe h hL' f' hb
    rw [boost_tale jp] at P
    have u : trace (L + extra v z (j + 1) c g) * b 0 ≤ ((1 + c) * trace L + (c ^ 2 + 2 * c) * g ^ 2 * T) * B₀ :=
      mul_le_mul bound b0 (hb.nonneg 0 ⟨le_rfl, zero_le_one⟩) ((trace_nonneg' hL'.nonneg).trans bound)
    have w : √r * (energy (chi e) b + trace (L + extra v z (j + 1) c g) * b 0 / 2) ≤ √r * (width (chi e) + ε / √r + ((1 + c) * trace L + (c ^ 2 + 2 * c) * g ^ 2 * T) * B₀ / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have x : √r * (width (chi e) + ε / √r + ((1 + c) * trace L + (c ^ 2 + 2 * c) * g ^ 2 * T) * B₀ / 2) = crown e + ε + A * ((1 + c) * trace L + (c ^ 2 + 2 * c) * g ^ 2 * T) := by
      have : √(r:ℝ) ≠ 0 := by positivity
      rw [crown, hA]; field_simp
    linarith
  have one : c * g * T = 2 * A * (1 + c) * c * g ^ 2 * T := by
    have : 2 * A * (1 + c) * g = 1 := by rw [hA]; linarith
    calc c * g * T = (2 * A * (1 + c) * g) * (c * g * T) := by rw [this, one_mul]
      _ = _ := by ring
  have last : A * c ^ 2 * g ^ 2 * t ≤ A * c ^ 2 * g ^ 2 * T := mul_le_mul_of_nonneg_left T1 (by positivity)
  rw [one] at key
  linarith

/-- The initial value of the bend. -/
def bend0 (e : Fin (r + 1) → Ev r) : ℝ := ser (up (up (chi e))) 0

/-- **The hypothesis of Lemma 6**: profiles near the width start strictly below `1/√h₀`. -/
def Lowstart (e : Fin (r + 1) → Ev r) : Prop := ∃ B₀ > 0, bend0 e * B₀ ^ 2 < 1 ∧ ∀ δ > 0, ∃ b, Good b ∧ energy (chi e) b ≤ width (chi e) + δ ∧ b 0 ≤ B₀

/-- **A uniform gap** for all feasible lists at small slack. -/
theorem lists_below (h : Simplex r e) (low : Lowstart e) : ∃ ε₀ > (0:ℝ), ∃ η > (0:ℝ), ∀ (p : ℕ) (v z : ℕ → Ev r), Feasible e p (ε₀ • 1) v z → tale p v z ≤ crown e - η := by
  obtain ⟨B₀, hB, h0, good⟩ := low
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  obtain ⟨c, hc, h1⟩ : ∃ c > 0, bend0 e * B₀ ^ 2 * (1 + c) ^ 2 < 1 := by
    have k : ContinuousAt (fun c : ℝ => bend0 e * B₀ ^ 2 * (1 + c) ^ 2) 0 := by fun_prop
    have l := k.eventually_lt_const (show bend0 e * B₀ ^ 2 * (1 + 0) ^ 2 < 1 by simpa using h0)
    obtain ⟨c, hc, c0⟩ := ((l.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨c, c0, hc⟩
  set g := (√r * B₀ * (1 + c))⁻¹ with hg
  have g0 : 0 < g := by positivity
  have g2 : r * g ^ 2 = (B₀ ^ 2 * (1 + c) ^ 2)⁻¹ := by
    rw [hg, inv_pow, mul_pow, mul_pow, Real.sq_sqrt r0.le]; field_simp
  have g3 : bend0 e < r * g ^ 2 := by
    rw [g2, ← one_div, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨t, ⟨K, t1⟩, ht⟩ : ∃ t, (ser (up (chi e)) t ≤ r * g ^ 2 * t ∧ t < 1) ∧ 0 < t := by
    have d := ser_deriv (Grow.of_summable (chi_curve h).slope) (show |(0:ℝ)| < 1 by simp)
    have s := (hasDerivAt_iff_tendsto_slope.mp d).eventually_lt_const g3
    have s' : ∀ᶠ t in 𝓝[>] (0:ℝ), _root_.slope (ser (up (chi e))) 0 t < r * g ^ 2 := s.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
    have o : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := (gt_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ⟨a, b⟩, t0⟩ := ((s'.and o).and (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨t, ⟨?_, b⟩, t0⟩
    have t0' : 0 < t := t0
    rw [slope_def_field, (chi_curve h).slope_zero, sub_zero, sub_zero, div_lt_iff₀ t0'] at a
    exact a.le
  have K' : clue e (t • 1) ≤ r * g ^ 2 * t := by rw [clue_slope h ⟨ht.le, t1⟩]; exact K
  have cg : √r * B₀ * (1 + c) * g = 1 := mul_inv_cancel₀ (by positivity)
  set G := √r * B₀ / 2 * c ^ 2 * g ^ 2 * t with hG
  have G0 : 0 < G := by positivity
  refine ⟨G / 2 / (√r * B₀ / 2 * (1 + c) * r), by positivity, G / 2, by positivity, fun p v z f => ?_⟩
  have := list_gap h hB hc g0 ht t1 cg K' good (PosSemidef.one.smul (by positivity)) f
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at this
  have e1 : √r * B₀ / 2 * (1 + c) * (G / 2 / (√r * B₀ / 2 * (1 + c) * r) * r) = G / 2 := by field_simp
  rw [e1] at this
  linarith
end GaussianCenters
#print axioms GaussianCenters.lists_below
