import FiveField
import FiveWhole
import PursuitFrameBall
/-! **The largest score over all frames**, compared with the mean log normalizer. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C L : ℝ} {n d : ℕ}

/-- The normalized score of a frame. -/
def score (F : Y → (Fin r → ℝ) → ℝ) (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) : ℝ := (√((n:ℝ) * d))⁻¹ * ∑ i, rowval F (z i) u

/-- The largest score. -/
def peak (F : Y → (Fin r → ℝ) → ℝ) (z : Fin n → Y × (Fin d → ℝ)) : ℝ := ⨆ u : St d (Fin r), score F z u

theorem heat_score (F : Y → (Fin r → ℝ) → ℝ) (n0 : 0 < n) (d0 : 0 < d) (β : ℝ) (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) :
    heat F (β * √((d:ℝ) / n)) z u = β * d * score F z u := by
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have s : √((d:ℝ) / n) = d * (√((n:ℝ) * d))⁻¹ := by
    rw [Real.sqrt_div d1.le, Real.sqrt_mul n1.le]
    have a := Real.sq_sqrt d1.le
    have p1 := Real.sqrt_pos.mpr n1
    have p2 := Real.sqrt_pos.mpr d1
    field_simp
    exact a
  rw [heat, ← Finset.mul_sum, score, s]; ring

theorem score_abs [Nonempty Y] (h : Loose C F) (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) : |score F z u| ≤ (√((n:ℝ) * d))⁻¹ * cost C 1 z := by
  rw [score, abs_mul, abs_of_nonneg (by positivity)]
  have := heat_le h 1 z u
  simp only [heat, one_mul] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem score_bdd [Nonempty Y] (h : Loose C F) (z : Fin n → Y × (Fin d → ℝ)) : BddAbove (range fun u : St d (Fin r) => score F z u) :=
  ⟨_, by rintro _ ⟨u, rfl⟩; exact (abs_le.mp (score_abs h z u)).2⟩

theorem score_le_peak [Nonempty Y] (h : Loose C F) (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) : score F z u ≤ peak F z := le_ciSup (score_bdd h z) u

theorem score_left [Nonempty Y] (h : Loose C F) (z : Fin n → Y × (Fin d → ℝ)) : Measurable (score (d := d) F z) :=
  (Finset.measurable_fun_sum _ fun i _ => h.left (z i)).const_mul _

theorem peak_abs [Nonempty Y] [Nonempty (St d (Fin r))] (h : Loose C F) (z : Fin n → Y × (Fin d → ℝ)) : |peak F z| ≤ (√((n:ℝ) * d))⁻¹ * cost C 1 z := by
  obtain ⟨u⟩ := ‹Nonempty (St d (Fin r))›
  have : Nonempty (St d (Fin r)) := ⟨u⟩
  exact abs_le.mpr ⟨(abs_le.mp (score_abs h z u)).1.trans (score_le_peak h z u), ciSup_le fun v => (abs_le.mp (score_abs h z v)).2⟩

instance : TopologicalSpace (St d (Fin r)) := inferInstanceAs (TopologicalSpace {U : Fin d → Fin r → ℝ // (of U)ᵀ * of U = 1})
instance : SecondCountableTopology (St d (Fin r)) := inferInstanceAs (SecondCountableTopology {U : Fin d → Fin r → ℝ // (of U)ᵀ * of U = 1})

theorem fr_cont : Continuous (fr : St d (Fin r) → Matrix (Fin d) (Fin r) ℝ) := continuous_subtype_val

theorem score_cont (hL : ∀ y, Lip L (onScores F y)) (z : Fin n → Y × (Fin d → ℝ)) : Continuous (score (d := d) F z) := by
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  have c : Continuous fun u : St d (Fin r) => (toLp 2 ((fr u)ᵀ *ᵥ (z i).2) : Ev r) :=
    (PiLp.continuous_toLp 2 _).comp ((fr_cont.matrix_transpose).matrix_mulVec continuous_const)
  exact (hL (z i).1).cont.comp c

theorem peak_meas [Nonempty Y] [Nonempty (St d (Fin r))] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) : Measurable (peak (d := d) (n := n) F) := by
  have e : peak (d := d) (n := n) F = fun z => ⨆ k : ℕ, score F z (TopologicalSpace.denseSeq (St d (Fin r)) k) := by
    funext z
    have b : BddAbove (range fun k : ℕ => score F z (TopologicalSpace.denseSeq (St d (Fin r)) k)) :=
      ⟨_, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (score_abs h z _)).2⟩
    refine le_antisymm (ciSup_le fun u => ?_) (ciSup_le fun k => score_le_peak h z _)
    have cl : IsClosed {u : St d (Fin r) | score F z u ≤ ⨆ k : ℕ, score F z (TopologicalSpace.denseSeq (St d (Fin r)) k)} := isClosed_le (score_cont hL z) continuous_const
    exact cl.closure_subset_iff.mpr (by rintro _ ⟨k, rfl⟩; exact le_ciSup b k) (TopologicalSpace.denseRange_denseSeq _ u)
  rw [e]
  refine Measurable.iSup fun k => (Finset.measurable_fun_sum _ fun i _ => ?_).const_mul _
  exact ((rowval_meas h.meas).comp measurable_prodMk_right).comp (measurable_pi_apply i)

theorem peak_int [Nonempty Y] [Nonempty (St d (Fin r))] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) : Integrable (peak (d := d) (n := n) F) (rowlaw ν n d) :=
  ((cost_int C 1).const_mul _).mono' (peak_meas h hL).aestronglyMeasurable (Eventually.of_forall fun z => peak_abs h z)

variable {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ]

/-- The log normalizer is at most the largest score. -/
theorem lz_le_peak [Nonempty Y] (h : Loose C F) (n0 : 0 < n) (d0 : 0 < d) {β : ℝ} (hβ : 0 ≤ β) (z : Fin n → Y × (Fin d → ℝ)) :
    lz ρ (heat F (β * √((d:ℝ) / n)) z) ≤ β * d * peak F z := by
  have b := exp_int (heat_left h.meas (β * √((d:ℝ) / n)) z) (heat_le h _ z) ρ
  rw [lz, Real.log_le_iff_le_exp (integral_exp_pos b)]
  refine (integral_mono b (integrable_const (Real.exp (β * d * peak F z))) fun u => Real.exp_le_exp.mpr ?_).trans_eq (by simp)
  rw [heat_score F n0 d0]
  exact mul_le_mul_of_nonneg_left (score_le_peak h z u) (by positivity)

/-! ### The field on frames -/

/-- The row value of a parameter of norm one. -/
def turnval (F : Y → (Fin r → ℝ) → ℝ) (a : Pr d r) (p : Y × (Fin d → ℝ)) : ℝ := onScores F p.1 (√r • cross a p.2)

/-- The parameter of a frame. -/
def point (u : St d (Fin r)) : Pr d r := (√r)⁻¹ • Projection.Law.vec (fr u)

theorem point_norm (hr : 0 < r) (u : St d (Fin r)) : ‖point u‖ = 1 := by
  have p : 0 < √(r:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  rw [point, norm_smul, vec_frame (Projection.Gibbs.fr_unit u), Real.norm_eq_abs, abs_of_pos (inv_pos.mpr p), inv_mul_cancel₀ p.ne']

theorem turn_point (hr : 0 < r) (u : St d (Fin r)) (p : Y × (Fin d → ℝ)) : turnval F (point u) p = rowval F p u := by
  have s : 0 < √(r:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have e : √r • cross (point u) p.2 = toLp 2 ((fr u)ᵀ *ᵥ p.2) := by
    ext j
    have : (fun i => point u (i, j)) = (√(r:ℝ))⁻¹ • fun i => fr u i j := rfl
    rw [PiLp.smul_apply, cross_apply, this, smul_dotProduct, smul_smul, mul_inv_cancel₀ s.ne', one_smul]
    rfl
  rw [turnval, e]; rfl

theorem turn_slide [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 ≤ L) : Slide (L * √r) ν (turnval (d := d) F) where
  meas a := by
    have : Measurable fun p : Y × (Fin d → ℝ) => (p.1, (√r • cross a p.2).ofLp) :=
      measurable_fst.prodMk ((PiLp.continuous_ofLp 2 _).measurable.comp (((cross_cont a).measurable.comp measurable_snd).const_smul √r))
    exact h.meas.comp this
  int a := by
    have m : Measurable (turnval (d := d) F a) := by
      have : Measurable fun p : Y × (Fin d → ℝ) => (p.1, (√r • cross a p.2).ofLp) :=
        measurable_fst.prodMk ((PiLp.continuous_ofLp 2 _).measurable.comp (((cross_cont a).measurable.comp measurable_snd).const_smul √r))
      exact h.meas.comp this
    have b (p : Y × (Fin d → ℝ)) : |turnval F a p| ≤ C * (1 + √r * ‖cross a p.2‖) := by
      refine (h.le p.1 _).trans_eq ?_
      congr 2
      rw [toLp_ofLp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have C0 := h.pos
    rcases (norm_nonneg a).eq_or_lt with e | ne
    · have a0 : a = 0 := norm_eq_zero.mp e.symm
      refine (integrable_const C).mono' m.aestronglyMeasurable (Eventually.of_forall fun p => (b p).trans_eq ?_)
      have : cross a p.2 = 0 := by rw [a0]; ext j; rw [cross_apply]; simp [dotProduct]
      rw [this]; simp
    · have w := (rush_heavy (ν := ν) (Y := Y) ne).self
      refine (((integrable_const (1:ℝ)).add (w.const_mul (√r * ‖a‖))).const_mul C).mono' m.aestronglyMeasurable (Eventually.of_forall fun p => (b p).trans ?_)
      refine mul_le_mul_of_nonneg_left ?_ C0
      simp only [Pi.add_apply]
      have q : ‖cross a p.2‖ ≤ ‖a‖ * rush a p := by
        have x : 0 ≤ ‖cross a p.2‖ / ‖a‖ := by positivity
        have y : ‖cross a p.2‖ / ‖a‖ ≤ rush a p := by rw [rush]; nlinarith
        rwa [div_le_iff₀ ne, mul_comm] at y
      rw [mul_assoc]
      linarith [mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg r)]
  le a b p := by
    refine ((hL p.1).abs _ _).trans ?_
    have e : √r • cross a p.2 - √r • cross b p.2 = √r • cross (a - b) p.2 := by
      rw [← smul_sub]; congr 1; ext j
      simp only [PiLp.sub_apply, cross_apply]
      rw [← sub_dotProduct]; rfl
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (a - b)]) (Real.sqrt_nonneg _)) L0

theorem turn_mean [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 ≤ L) (cen : ∀ y, mean (onScores F y) = 0) (hr : 0 < r) (hd : r ≤ d) (u : St d (Fin r)) :
    rowmean ν (turnval F) (point u) = 0 := by
  rw [rowmean, integral_prod _ ((turn_slide (ν := ν) h hL L0).int (point u))]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  have m : Measurable (F y) := h.meas.comp measurable_prodMk_left
  simp only [turn_point hr, rowval, Pi.zero_apply]
  rw [frame_score hd u m, ← gau_gauss m]
  exact cen y

theorem fld_score [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (L0 : 0 ≤ L) (cen : ∀ y, mean (onScores F y) = 0) (hr : 0 < r) (hd : r ≤ d) (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) :
    fld ν (turnval F) z (point u) = score F z u := by
  simp only [fld, turn_mean h hL L0 cen hr hd, sub_zero, turn_point hr]; rfl
end GaussianCenters
#print axioms GaussianCenters.fld_score
#print axioms GaussianCenters.peak_int
#print axioms GaussianCenters.lz_le_peak
