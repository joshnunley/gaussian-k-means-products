import FiveOpen
/-! **The limit of the mean log normalizer** for centered Lipschitz potentials with linear growth,
with any law of the marks. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr onScores onScores_meas infimum gauss fr_embed)
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} [Nonempty (Fin r)] {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {C L : ℝ}

/-- The choice of the exponent and the cut. -/
theorem choose_cut [Nonempty Y] (h : Loose C F) (cen : ∀ y, mean (onScores F y) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p q T : ℝ, p.HolderConjugate q ∧ 0 ≤ T ∧ p * q * tail (rest T F) ν ≤ ε ∧
      |p⁻¹ * cold (fun R => p ^ 2 * total (core T F) ν R) - cold (total F ν)| ≤ ε ∧ |p * cold (fun R => p⁻¹ ^ 2 * total (core T F) ν R) - cold (total F ν)| ≤ ε := by
  set M := (3 * C * size r) ^ 2 * square r with hM
  set c := cold (total F ν) with hc
  have M0 : 0 ≤ M := mul_nonneg (sq_nonneg _) square_nonneg
  have s1 := size_one (r := r)
  have C0 := h.pos
  set δ := min 1 (ε / (4 * (6 * M + |c| + 1))) with hδ
  have δ0 : 0 < δ := by positivity
  have δ1 : δ ≤ 1 := min_le_left _ _
  have δ2 : δ * (6 * M + |c| + 1) ≤ ε / 4 := by
    have := min_le_right 1 (ε / (4 * (6 * M + |c| + 1)))
    rw [← hδ, le_div_iff₀ (by positivity)] at this
    linarith
  set p := 1 + δ with hp
  have p1 : 1 < p := by linarith
  have hpq := Real.HolderConjugate.conjExponent p1
  set q := p.conjExponent
  have pp := hpq.pos
  have qp := hpq.symm.pos
  set t := (16 * M + 1) / ε with ht
  have t0 : 0 < t := by positivity
  have tM : t⁻¹ / 2 * M ≤ ε / 32 := by
    rw [ht, inv_div, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have lim := rest_tail (ν := ν) h cen
  have l1 := (lim.const_mul (p * q)).eventually (ge_mem_nhds (show p * q * 0 < ε by rw [mul_zero]; exact hε))
  have l2 := (lim.const_mul (t / 2)).eventually (ge_mem_nhds (show t / 2 * 0 < ε / 32 by rw [mul_zero]; positivity))
  obtain ⟨T, ⟨h1, h2⟩, hT⟩ := ((l1.and l2).and (eventually_ge_atTop 0)).exists
  have near := total_near (ν := ν) h hT t0
  have near' : Cap (fun R => total F ν R - total (core T F) ν R) (ε / 16) := fun R a b => (near R a b).trans (by linarith)
  have cF : Cap (total F ν) M := fun R a b => (total_loose h R a b).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ C0 (by nlinarith) 2) square_nonneg)
  have cT : Cap (total (core T F) ν) M := fun R a b => (total_loose (core_loose h hT) R a b).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) square_nonneg)
  have e1 := cold_multiple cF cT near' pp.le (by linarith)
  have ip : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ p1.le
  have ip0 : 0 < p⁻¹ := inv_pos.mpr pp
  have e2 := cold_multiple cF cT near' ip0.le (by linarith)
  have g1 : |p - 1| = δ := by rw [hp, add_sub_cancel_left, abs_of_pos δ0]
  have g2 : |p⁻¹ - 1| ≤ δ := by
    have : p⁻¹ - 1 = -(δ * p⁻¹) := by field_simp; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right δ0.le ip
  rw [g1] at e1
  have e2' : |cold (fun R => p⁻¹ ^ 2 * total (core T F) ν R) - c| ≤ ε / 16 + 3 * δ * M := e2.trans (by nlinarith)
  have b1 := mul_le_mul_of_nonneg_right g2 (abs_nonneg c)
  have b2 : δ * |c| + 6 * δ * M ≤ ε / 4 := by nlinarith
  have b3 : 0 ≤ δ * M := by positivity
  have b4 : 0 ≤ δ * |c| := by positivity
  refine ⟨p, q, T, hpq, hT, h1, ?_, ?_⟩
  · have d : p⁻¹ * cold (fun R => p ^ 2 * total (core T F) ν R) - c = p⁻¹ * (cold (fun R => p ^ 2 * total (core T F) ν R) - c) + (p⁻¹ - 1) * c := by ring
    rw [d]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ip0]
    have := (mul_le_of_le_one_left (abs_nonneg _) ip).trans e1
    linarith
  · have d : p * cold (fun R => p⁻¹ ^ 2 * total (core T F) ν R) - c = p * (cold (fun R => p⁻¹ ^ 2 * total (core T F) ν R) - c) + (p - 1) * c := by ring
    rw [d]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos pp, g1]
    have := mul_le_mul (show p ≤ 2 by linarith) e2' (abs_nonneg _) (by norm_num)
    linarith

/-- **The limit for centered Lipschitz potentials with linear growth.** -/
theorem whole_limit (h : Loose C F) (hL : ∀ y, Lip L (onScores F y)) (cen : ∀ y, mean (onScores F y) = 0)
    {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop atTop)
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, ∀ [MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)], Rotation.Invariant ((ρ k).map fr)) :
    Tendsto (fun k => free F ν (ρ k) (n k) √((d k : ℝ) / n k) / d k) atTop (𝓝 (cold (total F ν))) := by
  have : Nonempty Y := ν.nonempty_of_neZero
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨p, q, T, hpq, hT, h1, h2, h3⟩ := choose_cut (ν := ν) h cen (show 0 < ε / 4 by positivity)
  have pp := hpq.pos
  have qp := hpq.symm.pos
  have ip : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpq.lt.le
  have tl0 : 0 ≤ tail (rest T F) ν := integral_nonneg fun _ => by positivity
  have l1 := (core_limit (ν := ν) h hL hT pp.le hd hn ρ inv).const_mul p⁻¹
  have l2 := (core_limit (ν := ν) h hL hT (inv_pos.mpr pp).le hd hn ρ inv).const_mul p
  have sz : Tendsto (fun k => |q * √((d k : ℝ) / n k)|) atTop (𝓝 0) := by
    have a := (Real.continuous_sqrt.tendsto _).comp hn.inv_tendsto_atTop
    have b := (a.const_mul q).abs
    rw [Real.sqrt_zero, mul_zero, abs_zero] at b
    refine b.congr fun k => ?_
    simp only [Function.comp_apply, Pi.inv_apply, inv_div]
  obtain ⟨K, hK⟩ := eventually_atTop.mp (((Metric.tendsto_nhds.mp l1) (ε / 4) (by positivity)).and (((Metric.tendsto_nhds.mp l2) (ε / 4) (by positivity)).and ((sz.eventually (ge_mem_nhds zero_lt_one)).and ((hd.eventually_ge_atTop r).and ((hd.eventually_gt_atTop 0).and (hn.eventually_gt_atTop 0))))))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hK k hk.le
  have n0 : 0 < n k := by
    refine Nat.pos_of_ne_zero fun z => ?_
    rw [z] at a6; simp at a6
  have u1 := open_up (ν := ν) h cen hT hpq a4 a5 n0 a3 (ρ k)
  have u2 := open_down (ν := ν) h cen hT hpq a4 a5 n0 a3 (ρ k)
  rw [Real.dist_eq, abs_lt] at a1 a2 ⊢
  rw [abs_le] at h2 h3
  have qt : q * tail (rest T F) ν ≤ p * q * tail (rest T F) ν := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hpq.lt.le
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, h2.1, h2.2, h3.1, h3.2]
end GaussianCenters
#print axioms GaussianCenters.whole_limit
