import FiveLocal
import FiveBow
/-! **The full-data optimum**: the largest score over all tuples of sites converges in probability to `√r · P`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The largest product with a vertex, centered. -/
def crest (e : Fin (r + 1) → Ev r) (x : Ev r) : ℝ := top e x - mean (top e)

theorem crest_lip (h : Simplex r e) : Lip 1 (crest e) := fun x y => by have := top_lip h x y; unfold crest; linarith
theorem crest_sym : Sym e (crest e) := fun O π hO x => by simp only [crest, top_sym O π hO x]
theorem crest_mean (h : Simplex r e) : mean (crest e) = 0 := by
  have i := (top_lip h).mild.int 1
  change ∫ x, (top e x - mean (top e)) ∂gau 1 = 0
  rw [integral_sub i (integrable_const _)]; simp [mean]

/-- The coefficients of the scalar curve `χ`. -/
def chi (e : Fin (r + 1) → Ev r) : ℕ → ℝ := bow (crest e)

theorem chi_curve (h : Simplex r e) : Curve (chi e) := bow_curve h (crest_lip h) crest_sym (crest_mean h)
theorem chi_ser (h : Simplex r e) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : agree (crest e) (s • 1) = ser (chi e) s := bow_ser (crest_lip h) hs

/-- The constant `M_k`. -/
def crown (e : Fin (r + 1) → Ev r) : ℝ := √r * width (chi e)

theorem crown_cold [Nonempty (Fin r)] (h : Simplex r e) : Tendsto (fun β : ℝ => cold (fun R => β ^ 2 * agree (crest e) R) / β) atTop (𝓝 (crown e)) :=
  lip_width h (top_lip h) top_sym (chi_curve h) fun _ hs => chi_ser h hs

/-- The centered row value on plain vectors. -/
def crestrow (e : Fin (r + 1) → Ev r) (x : Fin r → ℝ) : ℝ := crest e (toLp 2 x)

theorem crest_loose (h : Simplex r e) : Loose (|crest e 0| + |(1:ℝ)|) (plain (crestrow e)) where
  meas := by
    have : Measurable (crestrow e) := (crest_lip h).mild.meas.comp (PiLp.continuous_toLp 2 _).measurable
    exact this.comp measurable_snd
  le _ x := (crest_lip h).mild.le _

theorem frame_best (h : Simplex r e) (X : Fin n → Fin d → ℝ) (u : St d (Fin r)) : framescore e X u ≤ best (crestrow e) X :=
  score_le_peak (crest_loose h) (unmark X) u

theorem frame_attain (hd : r ≤ d) (X : Fin n → Fin d → ℝ) {t : ℝ} (ht : 0 < t) : ∃ u : St d (Fin r), best (crestrow e) X - t < framescore e X u := by
  have := state_nonempty hd
  exact exists_lt_of_lt_ciSup (show best (crestrow e) X - t < ⨆ u : St d (Fin r), score (plain (crestrow e)) (unmark X) u from sub_lt_self _ ht)

/-- **The best score over frames.** -/
theorem frame_limit (h : Simplex r e) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => datalaw (n k) (d k) {X | t ≤ |best (crestrow e) X - crown e|}) atTop (𝓝 0) := by
  have : Nonempty (Fin r) := ⟨⟨0, h.pos⟩⟩
  exact best_limit h.pos (crest_loose h) (crest_lip h) one_pos (crest_mean h) hd hn (crown_cold h) ht

theorem worth_cap (A : Fin (r + 1) → Ev d) (x : Fin d → ℝ) : worth A x ≤ ‖(toLp 2 x : Ev d)‖ ^ 2 / 2 := worth_le fun j => by
  have := (le_abs_self _).trans (dot_le x (A j))
  nlinarith [sq_nonneg (‖(toLp 2 x : Ev d)‖ - ‖A j‖)]

theorem score_bound (h : Simplex r e) (X : Fin n → Fin d → ℝ) : BddAbove (range fun A : Fin (r + 1) → Ev d => sitescore e X A) := by
  obtain ⟨a0, -, -⟩ := pop_best h
  refine ⟨((n:ℝ)⁻¹ * ∑ l, ‖(toLp 2 (X l) : Ev d)‖ ^ 2 / 2 - mean (top e) ^ 2 / 2) / (mean (top e) * √((d:ℝ) / n)), ?_⟩
  rintro _ ⟨A, rfl⟩
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ _) (by positivity)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => worth_cap A _) (by positivity)

/-- The largest score of the data. -/
def topscore (e : Fin (r + 1) → Ev r) (X : Fin n → Fin d → ℝ) : ℝ := ⨆ A : Fin (r + 1) → Ev d, sitescore e X A

theorem crown_nonneg (h : Simplex r e) : 0 ≤ crown e := by
  refine mul_nonneg (Real.sqrt_nonneg _) (Real.sInf_nonneg ?_)
  rintro _ ⟨b, hb, rfl⟩
  exact energy_nonneg (chi_curve h) hb.toAdm

/-- **The largest score over all tuples of sites converges in probability** (first assertion of Theorem 1). -/
theorem full_limit (h : Simplex r e) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => (datalaw (n k) (d k)).real {X | t ≤ |topscore e X - crown e|}) atTop (𝓝 0) := by
  have M0 := crown_nonneg h
  have l1 := localize h hd hn 1 (show 0 < t / 2 by positivity)
  have l2 : Tendsto (fun k => (datalaw (n k) (d k)).real {X | t / 2 ≤ |best (crestrow e) X - crown e|}) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (frame_limit h hd hn (show 0 < t / 2 by positivity))
    rwa [ENNReal.toReal_zero] at this
  have l3 := l1.add l2
  rw [add_zero] at l3
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ l3
  have evn : ∀ᶠ k in atTop, 0 < n k := by
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    by_contra c
    rw [Nat.eq_zero_of_not_pos c] at hk
    simp at hk
  filter_upwards [evn, hd.eventually_gt_atTop 0, hd.eventually_ge_atTop r] with k n0 d0 rd
  refine (measureReal_mono fun X hX => ?_).trans (measureReal_union_le _ _)
  by_contra out
  rw [mem_union, not_or] at out
  obtain ⟨o1, o2⟩ := out
  have o2' : |best (crestrow e) X - crown e| < t / 2 := not_le.mp o2
  obtain ⟨b1, b2⟩ := abs_lt.mp o2'
  obtain ⟨q, -, hq⟩ := exists_nearest rd (mean (top e)) e
  have up : topscore e X < crown e + t := by
    refine lt_of_le_of_lt (ciSup_le fun A => (?_ : _ ≤ max (-1) (best (crestrow e) X + t / 2))) (max_lt (by linarith) (by linarith))
    by_cases c : -1 ≤ sitescore e X A
    · refine le_max_of_le_right ?_
      by_contra far
      refine o1 ⟨A, q A, hq A, c, ?_⟩
      have := frame_best h X (q A)
      linarith [not_le.mp far]
    · exact le_max_of_le_left (not_le.mp c).le
  have down : crown e - t < topscore e X := by
    obtain ⟨u, hu⟩ := frame_attain (e := e) rd X (show 0 < t / 2 by positivity)
    have := le_ciSup (score_bound h X) (sites (mean (top e)) e u)
    rw [score_sites h n0 d0] at this
    change _ ≤ topscore e X at this
    linarith
  have : t ≤ |topscore e X - crown e| := hX
  exact absurd (abs_lt.mpr ⟨by linarith, by linarith⟩) (not_lt.mpr this)
end GaussianCenters
#print axioms GaussianCenters.full_limit
