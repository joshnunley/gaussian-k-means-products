import FiveCap
import FiveMarkup
import FiveTop
import AccessNormal
/-! **Tags.** A linear part with bounded centered coefficients adds its second moment to the limit functional,
and raises the mean of the largest score by at most the value of a curve at zero (second half of Proposition 4). -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas gauss fr_embed)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {f : Ev r → ℝ} {w : Y → Ev r} {C L W : ℝ}

/-- A potential with a marked linear part. -/
def tag (f : Ev r → ℝ) (w : Y → Ev r) (y : Y) (x : Fin r → ℝ) : ℝ := f (toLp 2 x) + ⟪w y, toLp 2 x⟫

/-- Bounded centered marks. -/
structure Tags (ν : Measure Y) (w : Y → Ev r) (W : ℝ) : Prop where
  meas : Measurable w
  le : ∀ y, ‖w y‖ ≤ W
  cen : ∫ y, w y ∂ν = 0

namespace Tags
theorem int (h : Tags ν w W) : Integrable w ν := (integrable_const W).mono' h.meas.aestronglyMeasurable (Eventually.of_forall h.le)
theorem sq_int (h : Tags ν w W) : Integrable (fun y => ‖w y‖ ^ 2) ν :=
  (integrable_const (W ^ 2)).mono' (h.meas.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (h.le y) 2)
theorem pos [Nonempty Y] (h : Tags ν w W) : 0 ≤ W := (norm_nonneg _).trans (h.le (Classical.arbitrary Y))
end Tags

theorem tag_scores (f : Ev r → ℝ) (w : Y → Ev r) (y : Y) : onScores (tag f w) y = fun v => f v + ⟪w y, v⟫ := rfl

theorem tag_loose [Nonempty Y] (hf : Mild C f) (h : Tags ν w W) : Loose (C + W) (tag f w) where
  meas := (hf.meas.comp ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd)).add ((h.meas.comp measurable_fst).inner ((PiLp.continuous_toLp 2 _).measurable.comp measurable_snd))
  le y x := by
    have a := hf.le (toLp 2 x)
    have b := (abs_real_inner_le_norm (w y) (toLp 2 x)).trans (mul_le_mul_of_nonneg_right (h.le y) (norm_nonneg _))
    have := h.pos
    refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_)
    linarith

theorem tag_lip (hf : Lip L f) (h : Tags ν w W) (y : Y) : Lip (L + W) (onScores (tag f w) y) := fun u v => by
  have a := hf u v
  have b := (real_inner_le_norm (w y) (u - v)).trans (mul_le_mul_of_nonneg_right (h.le y) (norm_nonneg _))
  rw [inner_sub_right] at b
  rw [tag_scores]
  simp only
  linarith

theorem ray_int (R : Mt r) (x : Ev r) : Integrable (fun g : Ev r => ⟪x, g⟫) (gau R) := (IsGaussian.integrable_id (μ := gau R)).const_inner x

theorem ray_mean (R : Mt r) (x : Ev r) : ∫ g : Ev r, ⟪x, g⟫ ∂gau R = 0 := by
  have h := integral_inner (𝕜 := ℝ) (f := fun g : Ev r => g) (IsGaussian.integrable_id (μ := gau R)) x
  rw [h, integral_id_multivariateGaussian, inner_zero_right]

theorem ray_sq {R : Mt r} (hR : 0 ≤ R) (x : Ev r) : ∫ g : Ev r, ⟪x, g⟫ ^ 2 ∂gau R = x.ofLp ⬝ᵥ R *ᵥ x.ofLp := by
  have h := Access.gauss_sq (nonneg_iff_posSemidef.mp hR) x.ofLp
  rw [← h, Access.gauss, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by unfold dotProduct; fun_prop))]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem tag_mean (hf : Mild C f) (m0 : mean f = 0) (y : Y) : mean (onScores (tag f w) y) = 0 := by
  change ∫ v, (f v + ⟪w y, v⟫) ∂gau (1 : Mt r) = 0
  rw [integral_add (hf.int 1) (ray_int 1 _), ray_mean, add_zero]; exact m0

theorem inner_mild (x : Ev r) : Mild ‖x‖ fun v : Ev r => ⟪x, v⟫ := ⟨by fun_prop, fun v => (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))⟩

/-- The agreement with a linear part. -/
theorem agree_line (hf : Mild C f) {R : Mt r} (h0 : 0 ≤ R) (x : Ev r) :
    agree (fun v => f v + ⟪x, v⟫) R = agree f R + 2 * ⟪x, ∫ g, (∫ g', f (g + g') ∂gau (1 - R)) • g ∂gau R⟫ + x.ofLp ⬝ᵥ R *ᵥ x.ofLp := by
  have hx := inner_mild x
  set φ : Ev r → ℝ := fun g => ∫ g', f (g + g') ∂gau (1 - R) with hφ
  have mφ := hf.avg (1 - R)
  have e (g : Ev r) : ∫ g', (f (g + g') + ⟪x, g + g'⟫) ∂gau (1 - R) = φ g + ⟪x, g⟫ := by
    rw [integral_add ((hf.shift g).int _) ((hx.shift g).int _)]
    simp only [inner_add_right]
    rw [integral_add (integrable_const _) (ray_int _ _), ray_mean]
    simp [hφ]
  have i1 : Integrable (fun g => φ g ^ 2) (gau R) := mφ.sq_int R
  have i2 : Integrable (fun g => φ g * ⟪x, g⟫) (gau R) := mφ.mul_int hx R
  have i3 : Integrable (fun g : Ev r => ⟪x, g⟫ ^ 2) (gau R) := hx.sq_int R
  have iv : Integrable (fun g : Ev r => φ g • g) (gau R) := by
    have a : Mild 1 fun g : Ev r => ‖g‖ := ⟨by fun_prop, fun g => by rw [abs_of_nonneg (norm_nonneg _)]; linarith [norm_nonneg g]⟩
    refine (mφ.mul_int a R).norm.mono' (mφ.meas.smul measurable_id).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [norm_smul, norm_mul, norm_norm]
  have k := integral_inner (𝕜 := ℝ) iv x
  simp only [inner_smul_right] at k
  simp only [agree, e]
  have s (g : Ev r) : (φ g + ⟪x, g⟫) ^ 2 = φ g ^ 2 + 2 * (φ g * ⟪x, g⟫) + ⟪x, g⟫ ^ 2 := by ring
  simp only [s]
  have i4 : Integrable (fun g => φ g ^ 2 + 2 * (φ g * ⟪x, g⟫)) (gau R) := i1.add (i2.const_mul 2)
  rw [integral_add i4 i3, integral_add i1 (i2.const_mul 2), integral_const_mul, k, ray_sq h0]

/-- **The limit functional with marks.** -/
theorem tag_total [Nonempty Y] (hf : Mild C f) (h : Tags ν w W) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    total (tag f w) ν (s • 1) = agree f (s • 1) + s * ∫ y, ‖w y‖ ^ 2 ∂ν := by
  have h0 : (0 : Mt r) ≤ s • 1 := by have := scalar_mono (r := r) hs.1; rwa [zero_smul] at this
  have q (x : Ev r) : x.ofLp ⬝ᵥ (s • (1 : Mt r)) *ᵥ x.ofLp = s * ‖x‖ ^ 2 := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  simp only [total, tag_scores, agree_line hf h0, q]
  set V := ∫ g, (∫ g', f (g + g') ∂gau (1 - s • (1 : Mt r))) • g ∂gau (s • (1 : Mt r))
  have iV : Integrable (fun y => ⟪w y, V⟫) ν := h.int.inner_const V
  have zV : ∫ y, ⟪w y, V⟫ ∂ν = 0 := by
    have := integral_inner (𝕜 := ℝ) h.int V
    simp only [h.cen, inner_zero_right] at this
    rw [← this]
    exact integral_congr_ae (Eventually.of_forall fun y => real_inner_comm _ _)
  have i4 : Integrable (fun y => agree f (s • 1) + 2 * ⟪w y, V⟫) ν := (integrable_const _).add (iV.const_mul 2)
  rw [integral_add i4 (h.sq_int.const_mul s), integral_add (integrable_const _) (iV.const_mul 2), integral_const_mul, integral_const_mul, zV]
  simp

section limit
variable {n d : ℕ → ℕ} {c : ℕ → ℝ} {b : ℝ → ℝ}

/-- **The mean of the largest marked score** (Proposition 4, upper bound). -/
theorem tag_up [Nonempty (Fin r)] (hr : 0 < r) (hL : Lip L f) (L0 : 0 < L) (m0 : mean f = 0) (h : Tags ν w W) (hc : Curve c) (hG : ∀ s ∈ Icc (0:ℝ) 1, agree f (s • 1) = ser c s)
    (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) (hb : Good b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∫ z, peak (tag f w) z ∂rowlaw ν (n k) (d k) ≤ √r * (energy c b + (∫ y, ‖w y‖ ^ 2 ∂ν) * b 0 / 2) + δ := by
  have : Nonempty Y := ν.nonempty_of_neZero
  have lo := tag_loose hL.mild h
  have l0 : 0 ≤ ∫ y, ‖w y‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  refine peak_up hr lo (tag_lip hL h) (by have := h.pos; linarith) (tag_mean hL.mild m0) hd hn (fun τ hτ => ?_) hδ
  exact mark_up (k := 0) hc hr l0 (fun s hs => by rw [tag_total hL.mild h hs, hG s hs]; ring) (total_loose lo) hb hτ
end limit
end GaussianCenters
#print axioms GaussianCenters.tag_up
