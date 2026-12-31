import FiveWave
/-! **Agreements are regular.** They are bounded, they grow with the covariance at a bounded rate, and
moving a path to a grid costs little. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-- Bounds which hold for the agreements of nice functions and their nonnegative combinations. -/
structure Reg (c : Mt r → ℝ) (K : ℝ) : Prop where
  cap : Cap c K
  up : ∀ R R' : Mt r, 0 ≤ R → R ≤ R' → R' ≤ 1 → c R ≤ c R' ∧ c R' ≤ c R + K * (R' - R).trace
  grid : ∀ (p : Path r) (J : ℕ), gain c (p.grid J) ≤ gain c p + K / ((J + 1 : ℕ) : ℝ)

theorem trace_nonneg' {R : Mt r} (h : 0 ≤ R) : 0 ≤ R.trace := (nonneg_iff_posSemidef.mp h).trace_nonneg

theorem Reg.nonneg {c : Mt r → ℝ} {K : ℝ} (h : Reg c K) : 0 ≤ K := (abs_nonneg _).trans (h.cap 0 le_rfl zero_le_one)

theorem Reg.mono {c : Mt r → ℝ} {K K' : ℝ} (h : Reg c K) (k : K ≤ K') : Reg c K' where
  cap R h0 h1 := (h.cap R h0 h1).trans k
  up R R' h0 h1 h2 := ⟨(h.up R R' h0 h1 h2).1, (h.up R R' h0 h1 h2).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right k (trace_nonneg' (sub_nonneg.mpr h1))))⟩
  grid p J := (h.grid p J).trans (add_le_add le_rfl (div_le_div_of_nonneg_right k (Nat.cast_nonneg _)))

theorem Reg.add {c c' : Mt r → ℝ} {K K' : ℝ} (h : Reg c K) (h' : Reg c' K') : Reg (fun R => c R + c' R) (K + K') where
  cap R h0 h1 := (abs_add_le _ _).trans (add_le_add (h.cap R h0 h1) (h'.cap R h0 h1))
  up R R' h0 h1 h2 := by
    have a := h.up R R' h0 h1 h2
    have b := h'.up R R' h0 h1 h2
    constructor
    · linarith [a.1, b.1]
    · linarith [a.2, b.2]
  grid p J := by
    have a := h.grid p J
    have b := h'.grid p J
    rw [gain_add, gain_add, add_div]; linarith

theorem Reg.smul {c : Mt r → ℝ} {K : ℝ} (h : Reg c K) {a : ℝ} (ha : 0 ≤ a) : Reg (fun R => a * c R) (a * K) where
  cap R h0 h1 := by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (h.cap R h0 h1) ha
  up R R' h0 h1 h2 := by
    have b := h.up R R' h0 h1 h2
    refine ⟨mul_le_mul_of_nonneg_left b.1 ha, (mul_le_mul_of_nonneg_left b.2 ha).trans_eq (by ring)⟩
  grid p J := by
    rw [gain_smul, gain_smul]
    exact (mul_le_mul_of_nonneg_left (h.grid p J) ha).trans_eq (by ring)

theorem Reg.zero : Reg (r := r) (fun _ => 0) 0 where
  cap R _ _ := by simp
  up R R' _ _ _ := by simp
  grid p J := by rw [gain_zero, gain_zero]; simp

theorem Reg.sum {ι : Type*} (I : Finset ι) {c : ι → Mt r → ℝ} {K : ι → ℝ} (h : ∀ i, Reg (c i) (K i)) : Reg (fun R => ∑ i ∈ I, c i R) (∑ i ∈ I, K i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Reg.zero
  | insert i I hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

/-- One more part of the covariance. -/
theorem agree_step {δ : ℝ} {f : Ev r → ℝ} (h : Within δ f) {R S : Mt r} (hR : R.PosSemidef) (hS : S.PosSemidef) (h1 : R + S ≤ 1) :
    agree f (R + S) - agree f R = ∫ x, ((∫ g, (∫ g', f (x + g + g') ∂gau (1 - (R + S))) ^ 2 ∂gau S) - (∫ g, ∫ g', f (x + g + g') ∂gau (1 - (R + S)) ∂gau S) ^ 2) ∂gau R := by
  have hT : (1 - (R + S)).PosSemidef := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
  have w := h.avg (gau (1 - (R + S)))
  have a1 : agree f (R + S) = ∫ x, ∫ g, (∫ g', f (x + g + g') ∂gau (1 - (R + S))) ^ 2 ∂gau S ∂gau R := by
    have := shift_twice w.sq hR hS 0
    simp only [zero_add] at this
    rw [this, agree]
  have a2 : agree f R = ∫ x, (∫ g, ∫ g', f (x + g + g') ∂gau (1 - (R + S)) ∂gau S) ^ 2 ∂gau R := by
    have e : 1 - R = S + (1 - (R + S)) := by abel
    rw [agree, e]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [← shift_twice h hS hT])
  rw [a1, a2, integral_sub ((w.sq.avg (gau S)).int (gau R)) ((w.avg (gau S)).sq.int (gau R))]

theorem avg_lip {L B : ℝ} {f : Ev r → ℝ} (h : Tame L B f) (γ : Measure (Ev r)) [IsProbabilityMeasure γ] (x y : Ev r) : (∫ g, f (x + g) ∂γ) - ∫ g, f (y + g) ∂γ ≤ L * ‖x - y‖ := by
  have w : Within B f := ⟨h.continuous.measurable, h.bdd⟩
  rw [← integral_sub ((w.shift x).int γ) ((w.shift y).int γ)]
  calc _ ≤ ∫ _, L * ‖x - y‖ ∂γ := integral_mono (((w.shift x).int γ).sub ((w.shift y).int γ)) (integrable_const _) fun g => by
        have := h.lip (x + g) (y + g); rw [add_sub_add_right_eq_sub] at this; simp only [Pi.sub_apply]; linarith
    _ = _ := by simp

theorem variance_le {δ L : ℝ} {u : Ev r → ℝ} (h : Within δ u) (lip : ∀ x y, u x - u y ≤ L * ‖x - y‖) {S : Mt r} (hS : S.PosSemidef) (x : Ev r) :
    (∫ g, u (x + g) ^ 2 ∂gau S) - (∫ g, u (x + g) ∂gau S) ^ 2 ≤ L ^ 2 * S.trace := by
  have w := h.shift x
  have i := w.int (gau S)
  have i2 := w.sq.int (gau S)
  have e : (∫ g, u (x + g) ^ 2 ∂gau S) - (∫ g, u (x + g) ∂gau S) ^ 2 ≤ ∫ g, (u (x + g) - u x) ^ 2 ∂gau S := by
    have q (g : Ev r) : (u (x + g) - u x) ^ 2 = u (x + g) ^ 2 - 2 * u x * u (x + g) + u x ^ 2 := by ring
    simp only [q]
    have i3 : Integrable (fun g => u (x + g) ^ 2 - 2 * u x * u (x + g)) (gau S) := i2.sub (i.const_mul _)
    rw [integral_add i3 (integrable_const _), integral_sub i2 (i.const_mul _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [sq_nonneg ((∫ g, u (x + g) ∂gau S) - u x)]
  refine e.trans ?_
  rw [← gau_trace hS, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun g => sq_nonneg _) ((gau_moment S 2).const_mul _) (Eventually.of_forall fun g => ?_)
  have a := lip (x + g) x
  have b := lip x (x + g)
  rw [add_sub_cancel_left] at a
  rw [show x - (x + g) = -g by abel, norm_neg] at b
  simp only
  rw [← mul_pow]
  exact sq_le_sq' (by linarith) a

/-- **The agreement of a bounded Lipschitz function is regular.** -/
theorem agree_reg {L B : ℝ} {f : Ev r → ℝ} (h : Tame L B f) : Reg (agree f) (B ^ 2 + (r + 1) * L ^ 2) := by
  have w : Within B f := ⟨h.continuous.measurable, h.bdd⟩
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have L0 := sq_nonneg L
  have B0 := sq_nonneg B
  refine ⟨fun R h0 h1 => (agree_cap w R h0 h1).trans (by nlinarith), fun R R' h0 h1 h2 => ?_, fun p J => ?_⟩
  · have hR := nonneg_iff_posSemidef.mp h0
    have hS := nonneg_iff_posSemidef.mp (sub_nonneg.mpr h1)
    have e := agree_step w hR hS (by rw [add_sub_cancel]; exact h2)
    rw [add_sub_cancel] at e
    have u := w.avg (gau (1 - R'))
    have lip := avg_lip h (gau (1 - R'))
    have v0 (x : Ev r) := var_nonneg (γ := gau (R' - R)) (u.shift x)
    have v1 (x : Ev r) := variance_le u lip hS x
    have t0 := hS.trace_nonneg
    constructor
    · have : 0 ≤ agree f R' - agree f R := by rw [e]; exact integral_nonneg v0
      linarith
    · have : agree f R' - agree f R ≤ L ^ 2 * (R' - R).trace := by
        rw [e]
        have := integral_mono_of_nonneg (μ := gau R) (Eventually.of_forall v0) (integrable_const _) (Eventually.of_forall v1)
        simpa using this
      nlinarith [mul_nonneg r0 (mul_nonneg L0 t0), mul_nonneg B0 t0]
  · -- small multiples of the function on the grid
    set e := r * L ^ 2 / ((J + 1 : ℕ) : ℝ)
    have J0 : (0:ℝ) < ((J + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos J)
    have B1 : 0 ≤ B := (abs_nonneg _).trans (h.bdd 0)
    have key : gain (agree f) (p.grid J) ≤ gain (agree f) p + e := by
      have lim : Tendsto (fun a : ℝ => gain (agree f) p + e + 2 * (((p.l:ℝ) + 2) * (8 * (a * B ^ 3)) + ((J:ℝ) + 2) * (8 * (a * B ^ 3)))) (𝓝[>] 0) (𝓝 (gain (agree f) p + e + 2 * (((p.l:ℝ) + 2) * (8 * (0 * B ^ 3)) + ((J:ℝ) + 2) * (8 * (0 * B ^ 3))))) :=
        Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
      simp only [zero_mul, mul_zero, add_zero] at lim
      refine ge_of_tendsto lim ?_
      have small : ∀ᶠ a : ℝ in 𝓝[>] 0, a * B ≤ 1 / 8 := by
        have : Tendsto (fun a : ℝ => a * B) (𝓝[>] 0) (𝓝 (0 * B)) := Tendsto.mono_left (Continuous.tendsto (by fun_prop) 0) nhdsWithin_le_nhds
        rw [zero_mul] at this
        exact (this.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))).mono fun _ h => h.le
      filter_upwards [small, self_mem_nhdsWithin] with a ha a0
      have a0' : 0 < a := a0
      have t := tame_scale h a0'.le
      have wa : Within (a * B) fun x => a * f x := ⟨t.continuous.measurable, t.bdd⟩
      have s1 := (abs_le.mp (path_small ha wa t p)).2
      have s2 := (abs_le.mp (path_small ha wa t (p.grid J))).1
      have g := p.grid_chain J t 0
      have ea : agree (fun x => a * f x) = fun R => a ^ 2 * agree f R := funext fun R => agree_smul _ _ R
      rw [ea, gain_smul] at s1 s2
      have el : ((p.grid J).l : ℝ) = J := rfl
      rw [el] at s2
      have k : r * (a * L) ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) = a ^ 2 * e / 2 := by simp only [e]; field_simp
      rw [k] at g
      have k2 (n : ℝ) : (n + 2) * (8 * (a * B) ^ 3) = a ^ 2 * ((n + 2) * (8 * (a * B ^ 3))) := by ring
      rw [k2] at s1 s2
      have a2 : 0 < a ^ 2 := by positivity
      refine le_of_mul_le_mul_left ?_ a2
      linarith
    refine key.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by nlinarith) J0.le))
end GaussianCenters
#print axioms GaussianCenters.agree_reg
