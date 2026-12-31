import FiveScalar
/-! **Scalar paths are enough.** For a function with the symmetry of the simplex the limit functional is
nearly reached by a path whose values are multiples of the identity. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- All values are multiples of the identity. -/
def Flat (p : Path r) : Prop := ∀ j, p.q j = avg (p.q j) • 1

theorem level_flat (hr : 0 < r) (p : Path r) : Flat (level hr p) := fun j => by
  change avg (p.q j) • (1 : Mt r) = avg (avg (p.q j) • 1) • 1
  rw [avg_smul, avg_one hr, mul_one]

theorem dir_reg {ι : Type} [Fintype ι] [DecidableEq ι] {S T : ι → Ev r → ℝ} (hS : ∀ i, Fine (S i)) (hT : ∀ i, Fine (T i)) (i : ι) : ∃ K, Reg (dir S T i) K := by
  obtain ⟨L, B, t⟩ := (hS i).tame
  obtain ⟨L', B', t'⟩ := (hT i).tame
  exact ⟨_, (agree_reg t).add (agree_reg t')⟩

theorem trivial_A (r : ℕ) : (Path.trivial r).A = 0 := by
  have a := A_sum (Path.trivial r)
  have l : (Path.trivial r).l = 0 := rfl
  have q : (Path.trivial r).q 0 = 0 := rfl
  have d : D (Path.trivial r) (Path.trivial r).l = 1 := by
    rw [D, Path.E_last, Path.sum_jump, show (Path.trivial r).q (Fin.last _) = 0 from rfl, sub_zero]
  rw [q, ld, d, l, Matrix.mul_zero, trace_zero, det_one, Real.log_one, Finset.sum_range_zero] at a
  linarith

/-- The path has a jump at the time `1 / (2 m)` and at the time `1 / 2`. -/
theorem grid_times (p : Path r) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∃ i : Fin ((p.grid (2 * m * n - 1)).l + 1), 0 < i ∧ (p.grid (2 * m * n - 1)).s i = 1 / (2 * m)) ∧
      ∃ i : Fin ((p.grid (2 * m * n - 1)).l + 1), (p.grid (2 * m * n - 1)).s i = 1 / 2 := by
  have pos : 0 < 2 * m * n := by positivity
  have mn : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have mn0 : 0 < m * n := by positivity
  have e : 2 * m * n - 1 + 1 = 2 * m * n := Nat.sub_add_cancel pos
  have e' : 2 * m * n = 2 * (m * n) := by ring
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have s (k : ℕ) (hk : k < 2 * m * n - 1 + 1) : (p.grid (2 * m * n - 1)).s ⟨k, hk⟩ = (k:ℝ) / (2 * m * n) := by
    change ((k:ℕ):ℝ) / ((2 * m * n - 1 + 1 : ℕ) : ℝ) = _
    rw [e]; push_cast; rfl
  refine ⟨⟨⟨n, by change n < 2 * m * n - 1 + 1; omega⟩, Fin.lt_def.mpr hn, ?_⟩, ⟨m * n, by change m * n < 2 * m * n - 1 + 1; omega⟩, ?_⟩
  · refine (s n _).trans ?_; field_simp
  · refine (s (m * n) _).trans ?_; push_cast; field_simp

section main
variable [Nonempty (Fin r)] {f : Ev r → ℝ}

/-- **Scalar paths are enough.** -/
theorem flat_enough (he : Simplex r e) (hf : Fine f) (sf : Sym e f) {τ : ℝ} (hτ : 0 < τ) : ∃ p : Path r, Flat p ∧ p.A + gain (agree f) p / 2 ≤ cold (agree f) + τ := by
  obtain ⟨L, B, tf⟩ := hf.tame
  obtain ⟨K, hK⟩ : ∃ K, Reg (agree f) K := ⟨_, agree_reg tf⟩
  have K0 := hK.nonneg
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  -- the first jump
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * K / τ)
  have m0 : (0:ℝ) < m + 1 := by positivity
  set ε : ℝ := 1 / (2 * ((m + 1 : ℕ) : ℝ)) with hε
  have ε0 : 0 < ε := by positivity
  have εK : K * ε ≤ τ / 8 := by
    rw [div_lt_iff₀ hτ] at hm
    rw [hε]; push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  -- the closeness
  set H : ℝ := 8 * K + 12 + 4 * r with hH
  have H0 : 0 < H := by positivity
  set C : ℝ := r * H ^ 2 + 2 * r * H / ε + r * K + 1 with hC
  have C0 : 0 < C := by positivity
  set κ : ℝ := min (1 / (4 * H)) (τ / (8 * C)) with hκ
  have κ0 : 0 < κ := lt_min (by positivity) (by positivity)
  have κC : C * κ ≤ τ / 8 := by
    calc _ ≤ C * (τ / (8 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) C0.le
      _ = _ := by field_simp
  obtain ⟨J, hJ⟩ := same_pairs he hf sf (κ := κ / (r + 1) ^ 2) (by positivity)
  -- the waves
  set S := fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a) with hS
  set T := fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => cwave (beam e a) with hT
  choose k hk using fun a => dir_reg (S := S) (T := T) (fun a => swave_fine _) (fun a => cwave_fine _) a
  set W := ∑ a, k a with hW
  have hd : Reg (fun R => ∑ a, dir S T a R) W := Reg.sum _ hk
  have W0 := hd.nonneg
  set w := min (1 / (W + 1)) (τ / (8 * (W + 1))) with hw
  have w0 : 0 < w := lt_min (by positivity) (by positivity)
  have w1 : w * W ≤ 1 := by
    calc w * W ≤ 1 / (W + 1) * (W + 1) := mul_le_mul (min_le_left _ _) (by linarith) W0 (by positivity)
      _ = 1 := by field_simp
  have w2 : w * W ≤ τ / 8 := by
    calc w * W ≤ τ / (8 * (W + 1)) * (W + 1) := mul_le_mul (min_le_right _ _) (by linarith) W0 (by positivity)
      _ = _ := by field_simp
  have hR : Reg (waved e f J w) (K + w * W) := hK.add (hd.smul w0.le)
  have near : |cold (waved e f J w) - cold (agree f)| ≤ w * W := by
    refine cold_near hR.cap hK.cap fun R h0 h1 => ?_
    have : waved e f J w R - agree f R = w * ∑ a, dir S T a R := by change agree f R + w * ∑ a, dir S T a R - agree f R = _; ring
    simp only [this]
    exact (hd.smul w0.le).cap R h0 h1
  obtain ⟨η, η0, hη⟩ := hJ w w0
  set η' := min η (min 1 (τ / 8)) with hη'
  have η0' : 0 < η' := lt_min η0 (lt_min one_pos (by positivity))
  have η1 : η' ≤ η := min_le_left _ _
  have η2 : η' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have η3 : η' ≤ τ / 8 := (min_le_right _ _).trans (min_le_right _ _)
  -- a nearly optimal path on a grid
  have : Nonempty (Path r) := ⟨Path.trivial r⟩
  obtain ⟨p0, hp0⟩ := exists_lt_of_ciInf_lt (show cold (waved e f J w) < cold (waved e f J w) + η' / 2 by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + w * W) / η')
  have n0 : 0 < n := by
    have : (0:ℝ) < n := (div_nonneg hR.nonneg η0'.le).trans_lt hn
    exact_mod_cast this
  set p := p0.grid (2 * (m + 1) * n - 1) with hp
  obtain ⟨⟨i, hi, si⟩, i2, s2⟩ := grid_times p0 (Nat.succ_pos m) n0
  have pn : p.A + gain (waved e f J w) p / 2 ≤ cold (waved e f J w) + η' := by
    have a := p0.grid_A (2 * (m + 1) * n - 1)
    have b := hR.grid p0 (2 * (m + 1) * n - 1)
    have c : (K + w * W) / ((2 * (m + 1) * n - 1 + 1 : ℕ) : ℝ) ≤ η' := by
      have pos : 0 < 2 * (m + 1) * n := by positivity
      rw [Nat.sub_add_cancel pos, div_le_iff₀ (by exact_mod_cast pos)]
      rw [div_lt_iff₀ η0'] at hn
      have : (n:ℝ) ≤ ((2 * (m + 1) * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n (by positivity)
      nlinarith
    linarith
  have drift1 : ∫ t, drift e p t ∂time ≤ κ := by
    have := drift_le he p (κ := κ / (r + 1) ^ 2) (by positivity) (hη p (pn.trans (by linarith)))
    refine this.trans_eq ?_
    field_simp
  have pA : 4 * p.A + 4 * r ≤ H := by
    have a := cold_le hR.cap (Path.trivial r)
    have b := (abs_le.mp (hR.cap.gain (Path.trivial r))).2
    have c := (abs_le.mp (hR.cap.gain p)).1
    have d : (Path.trivial r).A = 0 := trivial_A r
    rw [hH]; linarith
  have nA := near_A he p i i2 hi s2 drift1 pA H0 (min_le_left _ _) κ0.le
  have nG := near_gain he p hK i hi drift1
  refine ⟨level he.pos (join p i hi), level_flat _ _, ?_⟩
  rw [si] at nA nG
  have q1 : 4 * r * H * κ / (1 / (2 * ((m + 1 : ℕ) : ℝ))) = 2 * (2 * r * H / ε * κ) := by rw [← hε]; field_simp; ring
  rw [q1] at nA
  have q2 : C * κ = r * H ^ 2 * κ + 2 * r * H / ε * κ + r * K * κ + κ := by rw [hC]; ring
  have q3 : gain (waved e f J w) p = gain (agree f) p + gain (fun R => w * ∑ a, dir S T a R) p := gain_add _ _ _
  have q4 := (abs_le.mp ((hd.smul w0.le).cap.gain p)).1
  have q5 := (abs_le.mp near).2
  rw [← hε] at nG
  have e1 : (level he.pos (join p i hi)).A ≤ p.A + r * H ^ 2 * κ + 2 * r * H / ε * κ := by linarith
  have e2 : gain (agree f) (level he.pos (join p i hi)) / 2 ≤ gain (agree f) p / 2 + K * ε + r * K * κ := by linarith
  linarith
end main
end GaussianCenters
#print axioms GaussianCenters.flat_enough
