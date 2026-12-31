import FiveNoise
/-! **Existence of Gaussian fields with continuous paths**, continued: the series converges in mean in the uniform norm, and
its sum is a centered Gaussian field with covariance `⟪φ a, φ b⟫`. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {ι : Type} {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {b : HilbertBasis ι ℝ H} {φ : E → H} {p : T → E} {K : ℝ}

/-- The coordinate functions of the field. -/
def wavelet (b : HilbertBasis ι ℝ H) (φ : E → H) (hφ : Continuous φ) (p : T → E) (hp : Continuous p) (i : ι) : C(T, ℝ) :=
  ⟨fun t => ⟪b i, φ (p t)⟫, continuous_const.inner (hφ.comp hp)⟩

theorem bessel (b : HilbertBasis ι ℝ H) (x : H) (s : Finset ι) : ∑ i ∈ s, ⟪b i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h := (b.hasSum_inner_mul_inner x x)
  have e (i : ι) : ⟪x, b i⟫ * ⟪b i, x⟫ = ⟪b i, x⟫ ^ 2 := by rw [real_inner_comm, sq]
  simp only [e, real_inner_self_eq_norm_sq] at h
  exact sum_le_hasSum s (fun i _ => sq_nonneg _) h

theorem parseval (b : HilbertBasis ι ℝ H) (x : H) : HasSum (fun i => ⟪b i, x⟫ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x)
  have e (i : ι) : ⟪x, b i⟫ * ⟪b i, x⟫ = ⟪b i, x⟫ ^ 2 := by rw [real_inner_comm, sq]
  simpa only [e, real_inner_self_eq_norm_sq] using h

/-- Far finite blocks of the series are small in mean, uniformly in the parameter. -/
theorem block_small (K0 : 0 < K) (hK : ∀ x y, ‖φ x - φ y‖ ≤ K * ‖x - y‖) (hφ : Continuous φ) (hp : Continuous p) (h1 : ∀ t, ‖p t‖ ≤ 1) (hE : 0 < Module.finrank ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ t, Disjoint t s → ∫ g, ‖∑ i ∈ t, g i • wavelet b φ hφ p hp i‖ ∂noise ι ≤ ε := by
  classical
  set N := Module.finrank ℝ E with hN
  have N1 : (0:ℝ) < N := Nat.cast_pos.mpr hE
  set c := K * √N with hc
  have c0 : 0 < c := mul_pos K0 (Real.sqrt_pos.mpr N1)
  obtain ⟨r, L, r0, r1, L1, hl, hb⟩ := exists_radius (show 0 < ε / 2 / c by positivity)
  -- a finite net of parameters
  obtain ⟨F, hF⟩ : ∃ F : Finset T, ∀ u, ∃ x ∈ F, dist (p u) (p x) ≤ r := by
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : T => {u | dist (p u) (p x) < r}) (fun x => isOpen_lt (hp.dist continuous_const) continuous_const) fun u _ => mem_iUnion.mpr ⟨u, by simpa using r0⟩
    refine ⟨F, fun u => ?_⟩
    obtain ⟨x, hx, hu⟩ := mem_iUnion₂.mp (hF (mem_univ u))
    exact ⟨x, hx, le_of_lt hu⟩
  set q : ℝ := ε / 2 / (F.card + 1) with hq
  have q0 : 0 < q := by positivity
  have far (x : T) : ∃ s : Finset ι, ∀ t, Disjoint t s → ∑ i ∈ t, ⟪b i, φ (p x)⟫ ^ 2 ≤ q ^ 2 := by
    obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp (parseval b (φ (p x))).summable) (q ^ 2) (by positivity)
    exact ⟨s, fun t ht => (le_abs_self _).trans (hs t ht).le⟩
  choose S hS using far
  refine ⟨F.biUnion S, fun t ht => ?_⟩
  let X (g : ι → ℝ) (a : E) : ℝ := c⁻¹ * ∑ i ∈ t, ⟪b i, φ a⟫ * g i
  have cX (g : ι → ℝ) : Continuous (X g) := continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_const.inner hφ).mul continuous_const)
  have mX (a : E) : Measurable fun g => X g a := (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).const_mul _).const_mul _
  have tails : Cover.Tails X {a : E | ‖a‖ ≤ 1} (noise ι) N := by
    intro x _ y _ ρ B hd ρ0 B0
    have e (g : ι → ℝ) : X g x - X g y = ∑ i ∈ t, c⁻¹ * ⟪b i, φ x - φ y⟫ * g i := by
      simp only [X]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_sub_right]; ring
    have v0 : 0 ≤ ρ ^ 2 / N := by positivity
    have w : ∑ i ∈ t, (c⁻¹ * ⟪b i, φ x - φ y⟫) ^ 2 ≤ (⟨ρ ^ 2 / N, v0⟩ : ℝ≥0) := by
      change _ ≤ ρ ^ 2 / N
      simp only [mul_pow]
      rw [← Finset.mul_sum]
      have b1 := bessel b (φ x - φ y) t
      have b2 : ‖φ x - φ y‖ ^ 2 ≤ (K * ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((hK x y).trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) K0.le)) 2
      refine (mul_le_mul_of_nonneg_left (b1.trans b2) (sq_nonneg _)).trans_eq ?_
      rw [hc, inv_pow, mul_pow, mul_pow, Real.sq_sqrt N1.le]; field_simp
    have tw := two_side (comb_mgf t (fun i => c⁻¹ * ⟪b i, φ x - φ y⟫) w) (mul_nonneg ρ0.le B0)
    simp only [← e] at tw
    refine tw.trans_eq ?_
    change 2 * Real.exp (-(ρ * B) ^ 2 / (2 * (ρ ^ 2 / N))) = _
    congr 2
    field_simp
  obtain ⟨G, G1, G2, G3, G4⟩ := modulus_mean (fun x hx => hx) cX mX hN.symm hE tails r0 r1 L1 hl
  have J (x : T) : Integrable (fun g : ι → ℝ => |∑ i ∈ t, ⟪b i, φ (p x)⟫ * g i|) (noise ι) := ((comb_two t _).integrable one_le_two).abs
  have dom : ∀ᵐ g ∂noise ι, ‖∑ i ∈ t, g i • wavelet b φ hφ p hp i‖ ≤ c * G g + ∑ x ∈ F, |∑ i ∈ t, ⟪b i, φ (p x)⟫ * g i| := by
    filter_upwards [G4] with g hg
    have v (u : T) : (∑ i ∈ t, g i • wavelet b φ hφ p hp i) u = ∑ i ∈ t, ⟪b i, φ (p u)⟫ * g i := by
      rw [ContinuousMap.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMap.smul_apply, smul_eq_mul, mul_comm]; rfl
    have est (u : T) : |∑ i ∈ t, ⟪b i, φ (p u)⟫ * g i| ≤ c * G g + ∑ x ∈ F, |∑ i ∈ t, ⟪b i, φ (p x)⟫ * g i| := by
      obtain ⟨x, hx, hu⟩ := hF u
      have a := hg (p u) (h1 u) (p x) (h1 x) hu
      simp only [X] at a
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr c0), inv_mul_le_iff₀ c0] at a
      have a2 := Finset.single_le_sum (f := fun x => |∑ i ∈ t, ⟪b i, φ (p x)⟫ * g i|) (fun _ _ => abs_nonneg _) hx
      have a3 := abs_sub_abs_le_abs_sub (∑ i ∈ t, ⟪b i, φ (p u)⟫ * g i) (∑ i ∈ t, ⟪b i, φ (p x)⟫ * g i)
      linarith
    rcases isEmpty_or_nonempty T with em | ⟨⟨u0⟩⟩
    · have z : ∑ i ∈ t, g i • wavelet b φ hφ p hp i = 0 := by ext u; exact em.elim u
      have F0 : F = ∅ := Finset.eq_empty_of_isEmpty F
      rw [z, norm_zero, F0, Finset.sum_empty, add_zero]
      exact mul_nonneg c0.le (G2 g)
    · refine (ContinuousMap.norm_le _ ((abs_nonneg _).trans (est u0))).mpr fun u => ?_
      rw [Real.norm_eq_abs, v]; exact est u
  have m := integral_mono_of_nonneg (Eventually.of_forall fun g => norm_nonneg _) ((G1.const_mul c).add (integrable_finsetSum F fun x _ => J x)) dom
  refine m.trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (G1.const_mul c) (integrable_finsetSum F fun x _ => J x), integral_const_mul, integral_finsetSum F fun x _ => J x]
  have p1 : c * ∫ g, G g ∂noise ι ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (G3.trans hb) c0.le).trans_eq ?_
    field_simp
  have p2 : ∑ x ∈ F, ∫ g : ι → ℝ, |∑ i ∈ t, ⟪b i, φ (p x)⟫ * g i| ∂noise ι ≤ ε / 2 := by
    refine (Finset.sum_le_card_nsmul F _ q fun x hx => ?_).trans ?_
    · exact comb_abs t _ q0 (hS x t (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem S hx) ht))
    · rw [nsmul_eq_mul, hq, mul_div_assoc']
      rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith
end GaussianCenters
#print axioms GaussianCenters.block_small
