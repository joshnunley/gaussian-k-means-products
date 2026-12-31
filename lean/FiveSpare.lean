import FiveTwist
/-! **The trace of the prediction matrix for little information**: `tr C(R) ≤ K(tr R) / r` when `tr R < 1`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {δ : ℝ} {f : Ev r → ℝ}

theorem Within.mild (h : Within δ f) : Mild δ f := ⟨h.meas, fun x => (h.le x).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h.le x)) (by linarith [norm_nonneg x]))⟩

theorem agree_most (h : Within δ f) (R : Mt r) : agree f R ≤ δ ^ 2 := by
  have w := (h.avg (gau (1 - R))).sq
  exact (le_abs_self _).trans (mean_abs w.le)

/-- The coefficients of a bounded function are summable. -/
theorem bow_total (h : Within δ f) : Summable (bow f) := by
  refine summable_of_sum_range_le (c := δ ^ 2) (bow_nonneg f) fun M => ?_
  have c : Tendsto (fun n : ℕ => ∑ m ∈ Finset.range M, bow f m * (1 - 1 / ((n:ℝ) + 1)) ^ m) atTop (𝓝 (∑ m ∈ Finset.range M, bow f m * (1 - 0) ^ m)) :=
    tendsto_finsetSum _ fun m _ => ((tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).pow m).const_mul _
  simp only [sub_zero, one_pow, mul_one] at c
  refine le_of_tendsto c (Eventually.of_forall fun n => ?_)
  have p : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have q : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have s := bow_sum h.mild (s := 1 - 1 / ((n:ℝ) + 1)) ⟨by linarith, by linarith⟩
  exact (s.summable.sum_le_tsum _ fun m _ => mul_nonneg (bow_nonneg f m) (pow_nonneg (by linarith) m)).trans (s.tsum_eq.trans_le (agree_most h _))

/-- The coefficients of the trace of the prediction matrix. -/
def clues (e : Fin (r + 1) → Ev r) (m : ℕ) : ℝ := ∑ i, bow (ballot e (axis i)) m

theorem clues_nonneg (m : ℕ) : 0 ≤ clues e m := Finset.sum_nonneg fun _ _ => bow_nonneg _ _

theorem clues_total (h : Simplex r e) : Summable (clues e) := summable_sum fun i _ => bow_total (ballot_within h (axis i))

theorem clue_ser (h : Simplex r e) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : clue e (s • 1) = ser (clues e) s := by
  rw [clue_agree h]
  have a := hasSum_sum fun i (_ : i ∈ Finset.univ) => bow_sum (ballot_within h (axis i)).mild hs
  rw [← a.tsum_eq, ser]
  exact tsum_congr fun m => by rw [clues, Finset.sum_mul]

theorem clue_mono (h : Simplex r e) {s t : ℝ} (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) : clue e (s • 1) ≤ clue e (t • 1) := by
  have a : (0 : Mt r) ≤ s • 1 := (scalar_mem ⟨h0, hst.trans h1⟩).1
  have b : (0 : Mt r) ≤ (t - s) • 1 := (scalar_mem ⟨sub_nonneg.mpr hst, by linarith⟩).1
  have k := clue_shift h (R := 0) (R' := s • 1) (D := (t - s) • 1) le_rfl a b (by rw [← add_smul, add_sub_cancel]; exact (scalar_mem ⟨h0.trans hst, h1⟩).2)
  rw [← add_smul, add_sub_cancel, zero_add] at k
  -- the first increment is nonnegative
  have z : clue e 0 ≤ clue e ((t - s) • 1) := by
    simp only [clue_agree h]
    refine Finset.sum_le_sum fun i _ => ?_
    have := agree_shift (ballot_within h (axis i)) (R := 0) (R' := 0) (D := (t - s) • 1) le_rfl le_rfl b (by rw [zero_add]; exact (scalar_mem ⟨sub_nonneg.mpr hst, by linarith⟩).2)
    have w := ballot_within h (axis i)
    have st := agree_step w PosSemidef.zero (nonneg_iff_posSemidef.mp b) (by rw [zero_add]; exact (scalar_mem ⟨sub_nonneg.mpr hst, by linarith⟩).2)
    rw [zero_add] at st
    refine sub_nonneg.mp ?_
    rw [st]
    refine integral_nonneg fun x => sub_nonneg.mpr ?_
    have w' := (w.avg (gau (1 - (0 + (t - s) • 1)))).shift x
    rw [zero_add] at w'
    exact mean_square w'.meas w'.le
  linarith

/-- A matrix is at most its trace. -/
theorem le_trace {R : Mt r} (h : 0 ≤ R) : R ≤ trace R • 1 := by
  have hR := nonneg_iff_posSemidef.mp h
  have hs : (trace R • (1 : Mt r)).IsHermitian := by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  refine le_of_quad hR.1 hs fun x => ?_
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hS
  have a : quad x R = ∑ i, (S i ⬝ᵥ x.ofLp) ^ 2 := by
    rw [hS, quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have b : trace R = ∑ i, S i ⬝ᵥ S i := by
    rw [hS, trace, ]
    simp only [diag_apply, mul_apply, transpose_apply, dotProduct]
    exact Finset.sum_comm
  have c : quad x (trace R • (1 : Mt r)) = trace R * (x.ofLp ⬝ᵥ x.ofLp) := by simp [quad, smul_mulVec]
  rw [a, c, b, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S i) x.ofLp
  simpa only [dotProduct, sq] using this

/-- A telescoping sum with a longer step. -/
theorem slide {c : ℕ → ℝ} {C : ℝ} (N n : ℕ) (h0 : ∀ i, 0 ≤ c i) (hC : ∀ j < N, c (n + j) ≤ C) : ∑ i ∈ Finset.range n, (c (i + N) - c i) ≤ N * C := by
  have a := Finset.sum_range_add c n N
  have b := Finset.sum_range_add c N n
  rw [Finset.sum_sub_distrib]
  have d : ∑ i ∈ Finset.range n, c (i + N) = ∑ i ∈ Finset.range n, c (N + i) := Finset.sum_congr rfl fun i _ => by rw [add_comm]
  have g : ∑ j ∈ Finset.range N, c (n + j) ≤ N * C := (Finset.sum_le_sum fun j hj => hC j (Finset.mem_range.mp hj)).trans_eq (by simp)
  have k : 0 ≤ ∑ j ∈ Finset.range N, c j := Finset.sum_nonneg fun _ _ => h0 _
  rw [add_comm N n] at b
  linarith

/-- The bound with a discretization. -/
theorem small_trace_step (h : Simplex r e) {R : Mt r} (h0 : 0 ≤ R) {n : ℕ} (n0 : 0 < n) (hn : trace R * ((n + (Fintype.card (Equiv.Perm (Fin (r + 1))) : ℕ) : ℕ) : ℝ) / n ≤ 1) :
    clue e R - clue e 0 ≤ clue e ((trace R * ((n + (Fintype.card (Equiv.Perm (Fin (r + 1))) : ℕ) : ℕ) : ℝ) / n) • 1) / r := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have n1 : (0:ℝ) < n := by exact_mod_cast n0
  set N := Fintype.card (Equiv.Perm (Fin (r + 1))) with hN
  have N0 : (0:ℝ) < N := by exact_mod_cast Fintype.card_pos
  set t := trace R with ht
  have t0 : 0 ≤ t := trace_nonneg' h0
  obtain ⟨U, hU⟩ := exists_turns h
  let c : ℕ → ℝ := fun i => if t * i / n ≤ 1 then clue e ((t * i / n) • 1) else 0
  have sc {x : ℝ} (hx : 0 ≤ x) : (0 : Mt r) ≤ x • 1 := smul_nonneg hx zero_le_one
  have sm {x y : ℝ} (hx : x ≤ y) : x • (1 : Mt r) ≤ y • 1 := smul_le_smul_of_nonneg_right hx zero_le_one
  have mon {i : ℕ} (hi : i ≤ n + N) : t * i / n ≤ 1 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hi) t0) n1.le).trans hn
  have step (i : ℕ) (hi : i < n) : r * N * (clue e (((i + 1 : ℕ) / n : ℝ) • R) - clue e ((i / n : ℝ) • R)) ≤ c (i + N) - c i := by
    set D : Mt r := (1 / n : ℝ) • R with hD
    have D0 : 0 ≤ D := smul_nonneg (by positivity) h0
    set X : Mt r := (t * i / n) • 1 with hX
    have X0 : 0 ≤ X := sc (by positivity)
    have e1 : ((i + 1 : ℕ) / n : ℝ) • R = (i / n : ℝ) • R + D := by rw [hD, ← add_smul]; congr 1; push_cast; ring
    have D1 : D ≤ (t / n) • 1 := by
      have := smul_le_smul_of_nonneg_left (le_trace h0) (show (0:ℝ) ≤ 1 / n by positivity)
      rw [smul_smul] at this; rwa [show t / n = 1 / n * trace R by rw [← ht]; ring]
    have B1 : (i / n : ℝ) • R ≤ X := by
      have := smul_le_smul_of_nonneg_left (le_trace h0) (show (0:ℝ) ≤ i / n by positivity)
      rw [smul_smul] at this; rwa [hX, show t * i / n = i / n * trace R by rw [← ht]; ring]
    have T1 : X + D ≤ 1 := by
      refine (add_le_add_right D1 X).trans ?_
      rw [hX, ← add_smul]
      refine (sm (y := 1) ?_).trans_eq (one_smul _ _)
      have := mon (i := i + 1) (by omega)
      push_cast at this
      calc _ = t * (i + 1) / n := by ring
        _ ≤ 1 := this
    have a := clue_shift h (R := (i / n : ℝ) • R) (smul_nonneg (by positivity) h0) B1 D0 T1
    rw [e1]
    -- all turned copies of the increment
    have tn (π) : clue e (X + U π * D * (U π)ᵀ) = clue e (X + D) := by
      obtain ⟨u, O, hO, q1, q2⟩ := hU π
      rw [← clue_turn h hO u q1 q2 (add_nonneg X0 D0) T1]
      have fix : U π * X * (U π)ᵀ = X := by rw [hX, Matrix.mul_smul, Matrix.smul_mul, turn_one u]
      rw [Matrix.mul_add, Matrix.add_mul, fix]
    have tot : ∑ p : Fin r × Equiv.Perm (Fin (r + 1)), U p.2 * D * (U p.2)ᵀ = (t * N / n) • (1 : Mt r) := by
      rw [Fintype.sum_prod_type]
      simp only [turns_sum h hU (nonneg_iff_posSemidef.mp D0).1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hD, trace_smul, smul_eq_mul, ← ht, ← hN]
      congr 1
      field_simp
    have k : X + (t * N / n) • (1 : Mt r) = (t * (i + N : ℕ) / n) • 1 := by rw [hX, ← add_smul]; congr 1; push_cast; ring
    have s := clue_super h (Finset.univ : Finset (Fin r × Equiv.Perm (Fin (r + 1)))) (D := fun p => U p.2 * D * (U p.2)ᵀ) (fun p => turn_nonneg D0) X0 (by
      rw [tot, k]; exact (sm (mon (by omega))).trans_eq (one_smul _ _))
    rw [tot, k] at s
    simp only [tn] at s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← hN] at s
    push_cast at s
    have c1 : c (i + N) = clue e ((t * (i + N : ℕ) / n) • 1) := if_pos (mon (by omega))
    have c2 : c i = clue e X := if_pos (mon (by omega))
    rw [c1, c2]; push_cast
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ (r:ℝ) * N by positivity)
    linarith
  have tel : ∑ i ∈ Finset.range n, (clue e (((i + 1 : ℕ) / n : ℝ) • R) - clue e ((i / n : ℝ) • R)) = clue e R - clue e 0 := by
    have := Finset.sum_range_sub (fun i : ℕ => clue e (((i : ℕ) / n : ℝ) • R)) n
    rw [this, div_self n1.ne', one_smul, Nat.cast_zero, zero_div, zero_smul]
  have b := Finset.sum_le_sum fun i hi => step i (Finset.mem_range.mp hi)
  rw [← Finset.mul_sum, tel] at b
  have sl := slide (c := c) (C := clue e ((t * ((n + N : ℕ) : ℝ) / n) • 1)) N n (fun i => by simp only [c]; split_ifs; exacts [clue_nonneg h _, le_rfl]) fun j hj => by
    have : c (n + j) = clue e ((t * (n + j : ℕ) / n) • 1) := if_pos (mon (by omega))
    rw [this]
    exact clue_mono h (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) t0) n1.le) hn
  rw [le_div_iff₀ r0]
  have := b.trans sl
  have : N * (r * (clue e R - clue e 0)) ≤ N * clue e ((t * ((n + N : ℕ) : ℝ) / n) • 1) := by linarith
  have := le_of_mul_le_mul_left this N0
  linarith

/-- **The bound for a small trace.** -/
theorem small_trace (h : Simplex r e) {R : Mt r} (h0 : 0 ≤ R) (h1 : trace R < 1) : clue e R - clue e 0 ≤ clue e (trace R • 1) / r := by
  set N := Fintype.card (Equiv.Perm (Fin (r + 1))) with hN
  have t0 : 0 ≤ trace R := trace_nonneg' h0
  have lim : Tendsto (fun n : ℕ => trace R * ((n + N : ℕ) : ℝ) / n) atTop (𝓝 (trace R)) := by
    have a : Tendsto (fun n : ℕ => trace R + trace R * N / n) atTop (𝓝 (trace R + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at a
    refine a.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast; field_simp
  have ev := lim.eventually_lt_const h1
  have con := ser_cont (a := clues e) clues_nonneg (clues_total h) (trace R) ⟨t0, h1.le⟩
  have inn : ∀ᶠ n : ℕ in atTop, trace R * ((n + N : ℕ) : ℝ) / n ∈ Icc (0:ℝ) 1 := ev.mono fun n hn => ⟨by positivity, hn.le⟩
  have c := (con.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, inn⟩)).div_const (r:ℝ)
  rw [clue_ser h ⟨t0, h1⟩]
  refine ge_of_tendsto c ?_
  filter_upwards [ev, eventually_gt_atTop 0] with n hn n0
  have := small_trace_step h h0 n0 hn.le
  rwa [clue_ser h ⟨by positivity, hn⟩] at this
end GaussianCenters
#print axioms GaussianCenters.small_trace
