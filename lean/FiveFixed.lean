import FivePaths
/-! **The largest score at a fixed dimension.** When the number of rows grows, `√d` times the mean of the largest score
tends to the mean of the supremum of the Gaussian field with the covariance of one row. Along any two choices of the
number of rows the mean of the largest score has the same limit points, which gives the replacement by the Gaussian field. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C L : ℝ} {d : ℕ}

instance : CompactSpace (St d (Fin r)) := by
  have b : Bornology.IsBounded {U : Fin d → Fin r → ℝ | (of U)ᵀ * of U = 1} := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin d → Fin r → ℝ)) (r := 1)).subset fun U hU => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    have a : ∑ l, U l j * U l j = 1 := by
      have := congrFun (congrFun hU j) j
      simpa only [mul_apply, transpose_apply, of_apply, one_apply_eq] using this
    have s := Finset.single_le_sum (f := fun l => U l j * U l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.mpr (s.trans_eq a)
  exact isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded (Projection.Gibbs.frames_closed d (Fin r)) b)

/-- The covariance of the values of one row at two frames. -/
def rowcov (F : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) (u v : St d (Fin r)) : ℝ := ∫ p, rowval F p u * rowval F p v ∂ν.prod (gauss (Fin d))

theorem row_meas (h : Loose C F) (u : St d (Fin r)) : Measurable fun p => rowval F p u :=
  h.meas.comp (measurable_fst.prodMk (((fr u)ᵀ.mulVecLin.continuous_of_finiteDimensional).measurable.comp measurable_snd))

theorem norm_two : MemLp (fun x : Fin d → ℝ => ‖(toLp 2 x : Ev d)‖) 2 (gauss (Fin d)) := by
  have p : MeasurePreserving (toLp 2 : (Fin d → ℝ) → Ev d) (gauss (Fin d)) (stdGaussian (Ev d)) := ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have a : MemLp (fun x : Ev d => ‖x‖) 2 (stdGaussian (Ev d)) := (IsGaussian.memLp_two_id (μ := stdGaussian (Ev d))).norm
  exact a.comp_measurePreserving p

theorem row_two (h : Loose C F) (u : St d (Fin r)) : MemLp (fun p => rowval F p u) 2 (ν.prod (gauss (Fin d))) := by
  have nl : MemLp (fun x : Fin d → ℝ => C * (1 + ‖(toLp 2 x : Ev d)‖)) 2 (gauss (Fin d)) := by
    have a : MemLp (fun x : Fin d → ℝ => (1:ℝ) + ‖(toLp 2 x : Ev d)‖) 2 (gauss (Fin d)) := (memLp_const (1:ℝ)).add norm_two
    exact a.const_mul C
  refine (nl.comp_measurePreserving (measurePreserving_snd (μ := ν) (ν := gauss (Fin d)))).mono' (row_meas h u).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  refine (h.le p.1 _).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · have := frame_norm u p.2; linarith
  · have := (abs_nonneg _).trans (h.le p.1 0)
    simpa using this

theorem row_mean (h : Loose C F) (cen : ∀ y, mean (onScores F y) = 0) (hd : r ≤ d) (u : St d (Fin r)) : ∫ p, rowval F p u ∂ν.prod (gauss (Fin d)) = 0 := by
  rw [integral_prod _ ((row_two h u).integrable one_le_two)]
  refine (integral_congr_ae (g := fun _ => (0:ℝ)) (Eventually.of_forall fun y => ?_)).trans (integral_zero _ _)
  have m : Measurable (F y) := h.meas.comp measurable_prodMk_left
  have a := frame_score hd u m
  have b := gau_gauss (r := r) m
  exact a.trans (b.symm.trans (cen y))

theorem root_score (d0 : 0 < d) {n : ℕ} (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) : √(d:ℝ) * score F z u = (√(n:ℝ))⁻¹ * ∑ i, rowval F (z i) u := by
  have q : 0 < √(d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr d0)
  rw [score, Real.sqrt_mul (Nat.cast_nonneg n), mul_inv]; field_simp

theorem point_cont : Continuous (point : St d (Fin r) → Pr d r) := by
  have : Continuous fun u : St d (Fin r) => Projection.Law.vec (fr u) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
    exact (continuous_apply p.2).comp ((continuous_apply p.1).comp fr_cont)
  exact this.const_smul (√(r:ℝ))⁻¹

variable {Ω : Type*} [MeasurableSpace Ω] {Z : St d (Fin r) → Ω → ℝ} {P : Measure Ω}

/-- **The limit at a fixed dimension.** -/
theorem fixed_limit [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 < L) (cen : ∀ y, mean (onScores F y) = 0) (hr : 0 < r) (hd : r ≤ d) (g : GaussField Z P (rowcov F ν)) :
    Integrable (fun ω => ⨆ u, Z u ω) P ∧ Tendsto (fun n : ℕ => √(d:ℝ) * ∫ z, peak F z ∂rowlaw ν n d) atTop (𝓝 (∫ ω, ⨆ u, Z u ω ∂P)) := by
  have d0 : 0 < d := hr.trans_le hd
  have ne := state_nonempty hd
  have q0 : 0 < √(d:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr d0)
  have pi (n : ℕ) := peak_int (ν := ν) (n := n) (d := d) h hL
  let x : ℕ → St d (Fin r) := TopologicalSpace.denseSeq (St d (Fin r))
  -- the finite maxima converge
  let φ (K : ℕ) (i : Fin (K + 1)) (p : Y × (Fin d → ℝ)) : ℝ := rowval F p (x i)
  have fin (K : ℕ) : Tendsto (fun n : ℕ => ∫ z, Finset.univ.sup' Finset.univ_nonempty (heap (φ K) n z).ofLp ∂rowlaw ν n d) atTop (𝓝 (∫ ω, GaussField.firsts Z K ω ∂P)) := by
    have := max_limit (μ := ν.prod (gauss (Fin d))) (φ := φ K) (fun i => row_meas h _) (fun i => row_two h _) (fun i => row_mean h cen hd _)
    rw [g.firsts_law K]
    exact this
  have hs (n K : ℕ) (z : Fin n → Y × (Fin d → ℝ)) : Finset.univ.sup' Finset.univ_nonempty (heap (φ K) n z).ofLp = Finset.univ.sup' Finset.univ_nonempty fun i : Fin (K + 1) => √(d:ℝ) * score F z (x i) := by
    congr 1; funext i; rw [root_score d0]; rfl
  have hi (n K : ℕ) : Integrable (fun z => Finset.univ.sup' Finset.univ_nonempty (heap (φ K) n z).ofLp) (rowlaw ν n d) := by
    have sq := heap_square (μ := ν.prod (gauss (Fin d))) (φ := φ K) (fun i => row_meas h _) (fun i => row_two h _) (fun i => row_mean h cen hd _) n
    refine ((integrable_const (1:ℝ)).add sq.1).mono' (max_cont.measurable.comp (heap_meas (fun i => row_meas h _) n)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    refine (max_abs _).trans ?_
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖heap (φ K) n z‖ - 1)]
  refine g.sup_limit (fun K ε hε => ?_) fun ε hε => ?_
  · filter_upwards [(fin K).eventually_const_lt (show ∫ ω, GaussField.firsts Z K ω ∂P - ε < _ by linarith)] with n hn
    refine hn.le.trans ?_
    rw [← integral_const_mul]
    refine integral_mono (hi n K) ((pi n).const_mul _) fun z => ?_
    simp only [hs]
    exact Finset.sup'_le _ _ fun i _ => mul_le_mul_of_nonneg_left (score_le_peak h z _) q0.le
  · have K0 : 0 < L * √r := mul_pos L0 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
    obtain ⟨δ, δ0, H⟩ := Slide.modulus (ν := ν) (m := r) K0 hr (show 0 < ε / (2 * √(d:ℝ)) by positivity)
    -- a finite net
    have net : ∃ K : ℕ, ∀ u : St d (Fin r), ∃ i : Fin (K + 1), dist (point u) (point (x i)) ≤ δ := by
      have op (i : ℕ) : IsOpen {u : St d (Fin r) | dist (point u) (point (x i)) < δ} := isOpen_lt (point_cont.dist continuous_const) continuous_const
      have cov : (univ : Set (St d (Fin r))) ⊆ ⋃ i, {u : St d (Fin r) | dist (point u) (point (x i)) < δ} := fun u _ => by
        obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq (St d (Fin r))).exists_mem_open (isOpen_lt (continuous_const.dist point_cont) continuous_const : IsOpen {v : St d (Fin r) | dist (point u) (point v) < δ}) ⟨u, by simpa using δ0⟩
        exact mem_iUnion.mpr ⟨i, hi⟩
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ op cov
      refine ⟨t.sup id, fun u => ?_⟩
      obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp (ht (mem_univ u))
      exact ⟨⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩, le_of_lt hu⟩
    obtain ⟨K, hK⟩ := net
    refine ⟨K, ?_⟩
    filter_upwards [(fin K).eventually_lt_const (show _ < ∫ ω, GaussField.firsts Z K ω ∂P + ε / 2 by linarith), eventually_gt_atTop 0] with n hn n0
    obtain ⟨m, m1, -, m3, m4⟩ := H d n d0 n0 (turnval F) (turn_slide h hL L0.le)
    have b : ∀ᵐ z ∂rowlaw ν n d, √(d:ℝ) * peak F z ≤ Finset.univ.sup' Finset.univ_nonempty (heap (φ K) n z).ofLp + √(d:ℝ) * m z := by
      filter_upwards [m4] with z hz
      rw [← le_div_iff₀' q0]
      refine ciSup_le fun u => ?_
      obtain ⟨i, hi⟩ := hK u
      have a := hz (point u) (point (x i)) (point_norm hr u).le (point_norm hr _).le hi
      rw [fld_score h hL L0.le cen hr hd, fld_score h hL L0.le cen hr hd] at a
      have b : √(d:ℝ) * score F z (x i) ≤ Finset.univ.sup' Finset.univ_nonempty (heap (φ K) n z).ofLp := by
        rw [hs]; exact Finset.le_sup' (fun i : Fin (K + 1) => √(d:ℝ) * score F z (x i)) (Finset.mem_univ i)
      rw [le_div_iff₀' q0]
      nlinarith [(abs_le.mp a).2]
    have c := integral_mono_ae ((pi n).const_mul _) ((hi n K).add (m1.const_mul _)) b
    simp only [Pi.add_apply] at c
    rw [integral_const_mul, integral_add (hi n K) (m1.const_mul _), integral_const_mul] at c
    have e : √(d:ℝ) * ∫ z, m z ∂rowlaw ν n d ≤ ε / 2 := by
      refine (mul_le_mul_of_nonneg_left m3 q0.le).trans_eq ?_
      field_simp
    linarith
end GaussianCenters
#print axioms GaussianCenters.fixed_limit
