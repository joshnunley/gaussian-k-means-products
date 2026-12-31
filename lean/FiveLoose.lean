import FiveMany
import FiveUncap
import PursuitFlat
/-! **Rows without a bound.** The mean log normalizer is defined for potentials with linear growth.
Splitting off a centered part costs, by Hölder's inequality, its second moment. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters

section state
variable {U : Type} [MeasurableSpace U] {σ : Measure U} [IsProbabilityMeasure σ]

/-- Hölder's inequality for log normalizers. -/
theorem lz_holder {w v : U → ℝ} (mw : Measurable w) (mv : Measurable v) {C D : ℝ} (hw : ∀ u, |w u| ≤ C) (hv : ∀ u, |v u| ≤ D) {p q : ℝ} (hpq : p.HolderConjugate q) :
    lz σ (fun u => w u + v u) ≤ p⁻¹ * lz σ (fun u => p * w u) + q⁻¹ * lz σ (fun u => q * v u) := by
  have pp := hpq.pos
  have qp := hpq.symm.pos
  have mem {f : U → ℝ} (mf : Measurable f) {E : ℝ} (hf : ∀ u, |f u| ≤ E) (s : ENNReal) : MemLp (fun u => Real.exp (f u)) s σ :=
    MemLp.of_bound mf.exp.aestronglyMeasurable (Real.exp E) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hf u)))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (μ := σ) (Eventually.of_forall fun u => (Real.exp_pos (w u)).le) (Eventually.of_forall fun u => (Real.exp_pos (v u)).le) (mem mw hw _) (mem mv hv _)
  have e1 (u) : Real.exp (w u) ^ p = Real.exp (p * w u) := by rw [← Real.exp_mul, mul_comm]
  have e2 (u) : Real.exp (v u) ^ q = Real.exp (q * v u) := by rw [← Real.exp_mul, mul_comm]
  simp only [e1, e2, ← Real.exp_add] at h
  have b1 (u) : |p * w u| ≤ p * C := by rw [abs_mul, abs_of_pos pp]; exact mul_le_mul_of_nonneg_left (hw u) pp.le
  have b2 (u) : |q * v u| ≤ q * D := by rw [abs_mul, abs_of_pos qp]; exact mul_le_mul_of_nonneg_left (hv u) qp.le
  have p1 := integral_exp_pos (exp_int (mw.const_mul p) b1 σ)
  have p2 := integral_exp_pos (exp_int (mv.const_mul q) b2 σ)
  have p0 := integral_exp_pos (exp_int (mw.add mv) (C := C + D) (fun u => (abs_add_le _ _).trans (add_le_add (hw u) (hv u))) σ)
  have := Real.log_le_log p0 h
  rw [Real.log_mul (Real.rpow_pos_of_pos p1 _).ne' (Real.rpow_pos_of_pos p2 _).ne', Real.log_rpow p1, Real.log_rpow p2, one_div, one_div] at this
  exact this
end state

variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ} {C K : ℝ} {d : ℕ}

/-- Potentials with linear growth, uniformly over the marks. -/
structure Loose (C : ℝ) (F : Y → (Fin r → ℝ) → ℝ) : Prop where
  meas : Measurable (Function.uncurry F)
  le : ∀ y x, |F y x| ≤ C * (1 + ‖(toLp 2 x : Ev r)‖)

theorem frame_norm (u : St d (Fin r)) (x : Fin d → ℝ) : ‖(toLp 2 ((fr u)ᵀ *ᵥ x) : Ev r)‖ ≤ ‖(toLp 2 x : Ev d)‖ := by
  have := (proj (fr u)).le_opNorm (toLp 2 x)
  rw [proj_apply] at this
  exact this.trans (mul_le_of_le_one_left (norm_nonneg _) (proj_norm u.2))

theorem rowval_meas (mF : Measurable (Function.uncurry F)) : Measurable (Function.uncurry (rowval (d := d) F)) := by
  have m : Measurable fun p : (Y × (Fin d → ℝ)) × St d (Fin r) => (fr p.2)ᵀ *ᵥ p.1.2 := by
    refine measurable_pi_lambda _ fun a => ?_
    simp only [mulVec, dotProduct, transpose_apply]
    refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ ((measurable_pi_apply i).comp measurable_fst.snd)
    exact (Projection.Gibbs.fr_meas i a).comp measurable_snd
  exact mF.comp (measurable_fst.fst.prodMk m)

namespace Loose
theorem pos [Nonempty Y] (h : Loose C F) : 0 ≤ C := by
  have := (abs_nonneg _).trans (h.le (Classical.arbitrary Y) 0)
  have n : (toLp 2 (0 : Fin r → ℝ) : Ev r) = 0 := rfl
  rw [n, norm_zero, add_zero, mul_one] at this
  exact this

theorem mul (h : Loose C F) (a : ℝ) : Loose (|a| * C) fun y x => a * F y x where
  meas := h.meas.const_mul a
  le y x := by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h.le y x) (abs_nonneg a)

theorem row (h : Loose C F) [Nonempty Y] (z : Y × (Fin d → ℝ)) (u : St d (Fin r)) : |rowval F z u| ≤ C * (1 + ‖(toLp 2 z.2 : Ev d)‖) :=
  (h.le _ _).trans (mul_le_mul_of_nonneg_left (by linarith [frame_norm u z.2]) h.pos)

theorem left (h : Loose C F) (z : Y × (Fin d → ℝ)) : Measurable (rowval (d := d) F z) := (rowval_meas h.meas).comp measurable_prodMk_left
end Loose

/-- The energy of all rows. -/
def heat (F : Y → (Fin r → ℝ) → ℝ) {n : ℕ} (a : ℝ) (z : Fin n → Y × (Fin d → ℝ)) (u : St d (Fin r)) : ℝ := ∑ i, a * rowval F (z i) u

/-- The law of all rows. -/
abbrev rowlaw (ν : Measure Y) (n d : ℕ) : Measure (Fin n → Y × (Fin d → ℝ)) := Measure.pi fun _ => ν.prod (gauss (Fin d))

/-- The mean log normalizer. -/
def free (F : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) (ρ : Measure (St d (Fin r))) (n : ℕ) (a : ℝ) : ℝ := ∫ z, lz ρ (heat F a z) ∂rowlaw ν n d

/-- A bound on the energy. -/
def cost (C a : ℝ) {n : ℕ} (z : Fin n → Y × (Fin d → ℝ)) : ℝ := ∑ i, |a| * (C * (1 + ‖(toLp 2 (z i).2 : Ev d)‖))

variable {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ] {n : ℕ}

theorem heat_joint (mF : Measurable (Function.uncurry F)) (a : ℝ) : Measurable (Function.uncurry (heat (d := d) (n := n) F a)) := by
  have : Measurable fun p : (Fin n → Y × (Fin d → ℝ)) × St d (Fin r) => ∑ i, a * rowval F (p.1 i) p.2 := Finset.measurable_fun_sum _ fun i _ => by
    have e : Measurable fun p : (Fin n → Y × (Fin d → ℝ)) × St d (Fin r) => (p.1 i, p.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact ((rowval_meas mF).comp e).const_mul a
  exact this

theorem heat_left (mF : Measurable (Function.uncurry F)) (a : ℝ) (z : Fin n → Y × (Fin d → ℝ)) : Measurable (heat (d := d) F a z) := (heat_joint mF a).comp measurable_prodMk_left

theorem heat_le [Nonempty Y] (h : Loose C F) (a : ℝ) (z : Fin n → Y × (Fin d → ℝ)) (u) : |heat (d := d) F a z u| ≤ cost C a z :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.row _ _) (abs_nonneg _))

theorem gauss_exp (c : ℝ) (k : ℕ) (d : ℕ) : Integrable (fun x : Fin d → ℝ => (‖(toLp 2 x : Ev d)‖ + 1) ^ k * Real.exp (c * (‖(toLp 2 x : Ev d)‖ + 1))) (gauss (Fin d)) := by
  have a := std_poly (r := d) k (c := 1) (s := c) zero_le_one
  rw [← map_pi_eq_stdGaussian] at a
  exact (integrable_map_measure (by fun_prop) (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mp a

theorem cost_int (C a : ℝ) : Integrable (cost (Y := Y) (d := d) (n := n) C a) (rowlaw ν n d) := by
  refine integrable_finsetSum _ fun i _ => ?_
  have g := gauss_exp 0 1 d
  simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at g
  have g2 : Integrable (fun p : Y × (Fin d → ℝ) => |a| * (C * (1 + ‖(toLp 2 p.2 : Ev d)‖))) (ν.prod (gauss (Fin d))) := by
    have := (g.const_mul (|a| * C)).comp_snd ν
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only; ring
  exact (measurePreserving_eval (fun _ : Fin n => ν.prod (gauss (Fin d))) i).integrable_comp_of_integrable g2

theorem free_meas (mF : Measurable (Function.uncurry F)) (a : ℝ) : Measurable fun z : Fin n → Y × (Fin d → ℝ) => lz ρ (heat F a z) :=
  ((heat_joint mF a).exp.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable.log

theorem free_int [Nonempty Y] (h : Loose C F) (a : ℝ) : Integrable (fun z : Fin n → Y × (Fin d → ℝ) => lz ρ (heat F a z)) (rowlaw ν n d) :=
  (cost_int C a).mono' (free_meas h.meas a).aestronglyMeasurable (Eventually.of_forall fun z => lz_bound (heat_left h.meas a z) (heat_le h a z))
end GaussianCenters
#print axioms GaussianCenters.free_int
