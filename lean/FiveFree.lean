import FiveBig
/-! **The limit of the mean log normalizer** for centered Lipschitz potentials with linear growth. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ} {C K L B : ℝ} {d : ℕ}

theorem free_scale (F : Y → (Fin r → ℝ) → ℝ) (ρ : Measure (St d (Fin r))) (n : ℕ) (b a : ℝ) : free (fun y x => b * F y x) ν ρ n a = free F ν ρ n (b * a) := by
  have e (z : Fin n → Y × (Fin d → ℝ)) : heat (fun y x => b * F y x) a z = heat F (b * a) z := by
    funext u; simp only [heat, rowval]; exact Finset.sum_congr rfl fun i _ => by ring
  simp only [free, e]

theorem tail_scale [Nonempty Y] (h : Loose C G) {b : ℝ} (hb : |b| ≤ 1) : tail (fun y x => b * G y x) ν ≤ tail G ν := by
  refine integral_mono ((h.mul b).tail_int) h.tail_int fun p => ?_
  have a : |b * G p.1 p.2| ≤ |G p.1 p.2| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb
  have a2 : (b * G p.1 p.2) ^ 2 ≤ G p.1 p.2 ^ 2 := sq_le_sq.mpr a
  exact mul_le_mul a2 (Real.exp_le_exp.mpr a) (Real.exp_pos _).le (sq_nonneg _)

/-- The second moment of the linear growth. -/
def square (r : ℕ) : ℝ := ∫ x : Ev r, (1 + ‖x‖) ^ 2 ∂gau (1 : Matrix (Fin r) (Fin r) ℝ)

theorem square_int : Integrable (fun x : Ev r => (1 + ‖x‖) ^ 2) (gau (1 : Matrix (Fin r) (Fin r) ℝ)) := by
  have : Mild 1 (fun x : Ev r => 1 + ‖x‖) := ⟨by fun_prop, fun x => by rw [one_mul, abs_of_nonneg (by positivity)]⟩
  exact this.sq_int 1

theorem Mild.square_le {f : Ev r → ℝ} (h : Mild C f) : ∫ x, f x ^ 2 ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) ≤ C ^ 2 * square r := by
  rw [square, ← integral_const_mul]
  refine integral_mono (h.sq_int 1) (square_int.const_mul _) fun x => ?_
  simp only
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h.le x) 2

theorem square_nonneg : 0 ≤ square r := integral_nonneg fun _ => sq_nonneg _

section one
variable [Nonempty Y] (h : Loose C F)
include h

theorem agree_loose (y : Y) {R : Matrix (Fin r) (Fin r) ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) : |agree (onScores F y) R| ≤ C ^ 2 * square r := by
  have p : 0 ≤ agree (onScores F y) R := integral_nonneg fun _ => sq_nonneg _
  rw [abs_of_nonneg p]
  exact (avg_sq (h.mild y) h0 h1).trans (h.mild y).square_le

theorem agree_loose_int {R : Matrix (Fin r) (Fin r) ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) : Integrable (fun y => agree (onScores F y) R) ν :=
  Integrable.of_bound (agree_marked h.meas R).aestronglyMeasurable _ (Eventually.of_forall fun y => agree_loose h y h0 h1)

theorem total_loose : Cap (total F ν) (C ^ 2 * square r) := fun _ h0 h1 => mean_le fun y => agree_loose h y h0 h1

/-- Cuts give nearly the same agreement. -/
theorem total_near {T t : ℝ} (hT : 0 ≤ T) (ht : 0 < t) : Cap (fun R => total F ν R - total (core T F) ν R) (t / 2 * tail (rest T F) ν + t⁻¹ / 2 * ((3 * C * size r) ^ 2 * square r)) := fun R h0 h1 => by
  have hc := core_loose h hT
  have hr := rest_loose h hT
  have hs : Loose (C + 2 * C * size r) fun y x => F y x + core T F y x := ⟨h.meas.add hc.meas, fun y x => (abs_add_le _ _).trans ((add_le_add (h.le y x) (hc.le y x)).trans_eq (by ring))⟩
  have c0 := h.pos
  have s1 := size_one (r := r)
  have i0 : Integrable (fun p : Y × (Fin r → ℝ) => rest T F p.1 p.2 ^ 2) (ν.prod (gauss (Fin r))) := by simpa using hr.weight_int (ν := ν) 0 2
  have q : ∫ y, ∫ x, rest T F y x ^ 2 ∂gauss (Fin r) ∂ν ≤ tail (rest T F) ν := by
    rw [← integral_prod _ i0]
    exact integral_mono i0 hr.tail_int fun p => le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _))
  have pt (y : Y) : |agree (onScores F y) R - agree (onScores (core T F) y) R| ≤ t / 2 * (∫ x, rest T F y x ^ 2 ∂gauss (Fin r)) + t⁻¹ / 2 * ((3 * C * size r) ^ 2 * square r) := by
    refine (agree_close (h.mild y) (hc.mild y) h0 h1 ht).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    · have my : Measurable fun x => rest T F y x ^ 2 := (hr.meas.comp measurable_prodMk_left).pow_const 2
      exact (gau_gauss (r := r) my).le
    · refine ((hs.mild y).square_le).trans (mul_le_mul_of_nonneg_right ?_ square_nonneg)
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      nlinarith
  have j := (i0.integral_prod_left.const_mul (t / 2)).add (integrable_const (μ := ν) (t⁻¹ / 2 * ((3 * C * size r) ^ 2 * square r)))
  have m := norm_integral_le_of_norm_le (f := fun y => agree (onScores F y) R - agree (onScores (core T F) y) R) j (Eventually.of_forall pt)
  simp only [Pi.add_apply] at m
  rw [integral_sub (agree_loose_int h h0 h1) (agree_loose_int hc h0 h1), integral_add (i0.integral_prod_left.const_mul (t / 2)) (integrable_const _), integral_const_mul] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  refine m.trans ?_
  have := mul_le_mul_of_nonneg_left q (show 0 ≤ t / 2 by positivity)
  linarith
end one

theorem total_smul (b : ℝ) (F : Y → (Fin r → ℝ) → ℝ) : total (fun y x => b * F y x) ν = fun R => b ^ 2 * total F ν R := by
  funext R
  rw [total, total, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => agree_smul b (onScores F y) R)

/-- The limit for multiples of a cut. -/
theorem core_limit [Nonempty (Fin r)] [Nonempty Y] (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) {T : ℝ} (hT : 0 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop)
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, ∀ [MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)], Rotation.Invariant ((ρ k).map fr)) :
    Tendsto (fun k => free (core T F) ν (ρ k) (n k) (b * √((d k : ℝ) / n k)) / d k) atTop (𝓝 (cold fun R => b ^ 2 * total (core T F) ν R)) := by
  have hF (y : Y) : Tame (b * L) (b * (2 * T)) (onScores (fun y x => b * core T F y x) y) := tame_scale (core_tame h hL hT y) hb
  have cen (y : Y) : ∫ g, onScores (fun y x => b * core T F y x) y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
    change ∫ g, b * onScores (core T F) y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0
    rw [integral_const_mul, core_cen h hT y, mul_zero]
  have mF : Measurable (Function.uncurry fun y x => b * core T F y x) := (core_joint h.meas T).const_mul b
  have lim := many_rows (ν := ν) mF hF cen hd hn ρ inv
  rw [total_smul] at lim
  refine lim.congr' ?_
  filter_upwards [hd.eventually_ge_atTop r] with k hk
  rw [← free_scale, press_pi hk mF (fun y x => (hF y).bdd (toLp 2 x)) cen]
  rfl
end GaussianCenters
#print axioms GaussianCenters.core_limit
