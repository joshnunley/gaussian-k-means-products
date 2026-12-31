import FiveSimplex
import FiveMono
import FiveTurn
/-! **Nearly optimal paths look the same in all directions.** The potential has the symmetry of the
simplex. With small waves along all differences of two vectors of the simplex added, every nearly
optimal path has nearly the same quadratic form along all these differences. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (at_pos at_cap at_mono)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The unit vector along the difference of two vectors of the simplex. -/
def pair (e : Fin (r + 1) → Ev r) (a : Fin (r + 1) × Fin (r + 1)) : Ev r := (√(2 * (r + 1) / r))⁻¹ • (e a.1 - e a.2)

theorem Simplex.gap (h : Simplex r e) {i j : Fin (r + 1)} (n : i ≠ j) : ‖e i - e j‖ ^ 2 = 2 * (r + 1) / r := by
  have r0 : (r:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  rw [norm_sub_sq_real, h.norm, h.norm, h.off i j n]; field_simp; ring

theorem pair_norm (h : Simplex r e) {a : Fin (r + 1) × Fin (r + 1)} (n : a.1 ≠ a.2) : ‖pair e a‖ = 1 := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have g : ‖e a.1 - e a.2‖ = √(2 * (r + 1) / r) := by rw [← h.gap n, Real.sqrt_sq (norm_nonneg _)]
  have p : 0 < √(2 * ((r:ℝ) + 1) / r) := Real.sqrt_pos.mpr (by positivity)
  rw [pair, norm_smul, g, norm_inv, Real.norm_of_nonneg p.le, inv_mul_cancel₀ p.ne']

/-- The wave vectors. -/
def beam (e : Fin (r + 1) → Ev r) {J : ℕ} (a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1)) : Ev r := √((a.2 : ℕ) : ℝ) • pair e a.1

theorem beam_quad {J : ℕ} (a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1)) (R : Mt r) : quad (beam e a) R = ((a.2 : ℕ) : ℝ) * quad (pair e a.1) R := by
  rw [beam, quad_smul_vec, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The base agreement with small waves. -/
def waved (e : Fin (r + 1) → Ev r) (f : Ev r → ℝ) (J : ℕ) (w : ℝ) : Mt r → ℝ :=
  mixed f (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) w

theorem wave_dir {J : ℕ} (a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1)) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    dir (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) a R = Real.exp (-‖beam e a‖ ^ 2) * (Real.exp (((a.2 : ℕ) : ℝ) * quad (pair e a.1) R) - 1) := by
  rw [dir, wave_agree _ h0 h1, beam_quad]

theorem wave_cap {J : ℕ} (a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1)) :
    Cap (dir (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) a) 1 := fun R h0 h1 => by
  rw [dir, wave_agree _ h0 h1]
  have q0 := quad_nonneg (beam e a) h0
  have q1 := quad_mono (beam e a) h1
  rw [quad_one] at q1
  have a1 : 1 ≤ Real.exp (quad (beam e a) R) := Real.one_le_exp q0
  have a2 : Real.exp (-‖beam e a‖ ^ 2) * Real.exp (quad (beam e a) R) ≤ 1 := by rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
  have a3 := Real.exp_pos (-‖beam e a‖ ^ 2)
  rw [abs_of_nonneg (mul_nonneg a3.le (by linarith))]
  linarith

/-- The symmetry of the simplex. -/
def Sym (e : Fin (r + 1) → Ev r) (f : Ev r → ℝ) : Prop := ∀ O : Ev r ≃ₗᵢ[ℝ] Ev r, ∀ π : Equiv.Perm (Fin (r + 1)), (∀ i, O (e i) = e (π i)) → ∀ x, f (O x) = f x

theorem pair_back {O : Ev r ≃ₗᵢ[ℝ] Ev r} {π : Equiv.Perm (Fin (r + 1))} (h : ∀ i, O (e i) = e (π i)) (a : Fin (r + 1) × Fin (r + 1)) : O.symm (pair e a) = pair e (π.symm a.1, π.symm a.2) := by
  have b (i) : O.symm (e i) = e (π.symm i) := by rw [LinearIsometryEquiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  rw [pair, pair, map_smul, map_sub, b, b]

/-- A permutation which takes one pair to another pair. -/
theorem exists_perm {i j k l : Fin (r + 1)} (h : i ≠ j) (h' : k ≠ l) : ∃ π : Equiv.Perm (Fin (r + 1)), π k = i ∧ π l = j := by
  refine ⟨Equiv.swap (Equiv.swap k i l) j * Equiv.swap k i, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Equiv.swap_apply_of_ne_of_ne (fun c => h' ?_) h
    have := congrArg (Equiv.swap k i) c
    rwa [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

section near
variable [Nonempty (Fin r)] {f : Ev r → ℝ}

/-- The gains of the waves along two pairs. -/
theorem waves_near (he : Simplex r e) (hf : Fine f) (sf : Sym e f) (J : ℕ) {w δ η : ℝ} (hw : 0 < w) (h0 : 0 ≤ δ) (hδ : δ ≤ w) {p : Path r}
    (hp : p.A + gain (waved e f J w) p / 2 ≤ cold (waved e f J w) + η) {a b : Fin (r + 1) × Fin (r + 1)} (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) (m : Fin (J + 1)) :
    δ * (gain (dir (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) (b, m)) p -
      gain (dir (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) (a, m)) p) ≤ 4 * η + 2 * δ ^ 2 / w := by
  obtain ⟨π, h1, h2⟩ := exists_perm ha hb
  obtain ⟨O, hO⟩ := he.turn π
  obtain ⟨U, hU, uO, uO'⟩ := exists_matrix O
  obtain ⟨L, B, tf⟩ := hf.tame
  have wf : Within B f := ⟨tf.continuous.measurable, tf.bdd⟩
  set S := fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a) with hS
  set T := fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => cwave (beam e a) with hT
  have nb (c : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1)) : ‖beam e ((π.symm c.1.1, π.symm c.1.2), c.2)‖ = ‖beam e c‖ := by
    rw [beam, beam, norm_smul, norm_smul, ← pair_back hO c.1, O.symm.norm_map]
  have dt (c : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1)) (R : Mt r) (r0 : 0 ≤ R) (r1 : R ≤ 1) : dir S T c (U * R * Uᵀ) = dir S T ((π.symm c.1.1, π.symm c.1.2), c.2) R := by
    have t0 := turn_nonneg (U := U) r0
    have t1 : U * R * Uᵀ ≤ 1 := by
      have := turn_nonneg (U := U) (sub_nonneg.mpr r1)
      rw [turn_sub, turn_one hU] at this; exact sub_nonneg.mp this
    rw [wave_dir _ t0 t1, wave_dir _ r0 r1, nb, quad_turn, uO', pair_back hO]
  have mt (R : Mt r) (r0 : 0 ≤ R) (r1 : R ≤ 1) : waved e f J w (U * R * Uᵀ) = waved e f J w R := by
    have q : (fun x => f (act U x)) = f := funext fun x => by rw [uO, sf O π hO]
    change agree f (U * R * Uᵀ) + w * ∑ c, dir S T c (U * R * Uᵀ) = agree f R + w * ∑ c, dir S T c R
    rw [agree_turn hU wf r0 r1, q]
    congr 2
    simp only [dt _ R r0 r1]
    exact Fintype.sum_equiv ((π.symm.prodCongr π.symm).prodCongr (Equiv.refl _)) _ _ fun c => rfl
  have hp' : (turned hU p).A + gain (waved e f J w) (turned hU p) / 2 ≤ cold (waved e f J w) + η := by
    rw [turned_A, turned_gain, gain_congr mt]; exact hp
  have := direction_near (S := S) (T := T) hf (fun a => swave_fine _) (fun a => cwave_fine _) (a, m) (wave_cap (a, m)) hw h0 hδ hp hp'
  rw [turned_gain, gain_congr (dt (a, m))] at this
  have eb : (π.symm a.1, π.symm a.2) = b := by
    rw [← h1, ← h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  simp only [eb, mul_one] at this
  exact this

/-- The quadratic form along a pair as a function of time. -/
def track (e : Fin (r + 1) → Ev r) (p : Path r) (a : Fin (r + 1) × Fin (r + 1)) (t : ℝ) : ℝ := quad (pair e a) (p.at' t)

theorem track_mono (p : Path r) (a) : Monotone (track e p a) := fun _ _ h => quad_mono _ (at_mono p h)

theorem track_mem (he : Simplex r e) (p : Path r) {a : Fin (r + 1) × Fin (r + 1)} (ha : a.1 ≠ a.2) (t : ℝ) : track e p a t ∈ Icc (0:ℝ) 1 := by
  refine ⟨quad_nonneg _ (at_pos p t), (quad_mono _ (at_cap p t)).trans ?_⟩
  rw [quad_one, pair_norm he ha]; norm_num

/-- The unit interval of time. -/
abbrev time : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsProbabilityMeasure time := ⟨by simp [time]⟩

/-- **All pairs have nearly the same track.** -/
theorem same_pairs (he : Simplex r e) (hf : Fine f) (sf : Sym e f) {κ : ℝ} (hκ : 0 < κ) : ∃ J : ℕ, ∀ w > 0, ∃ η > 0, ∀ p : Path r,
    p.A + gain (waved e f J w) p / 2 ≤ cold (waved e f J w) + η → ∀ a b : Fin (r + 1) × Fin (r + 1), a.1 ≠ a.2 → b.1 ≠ b.2 → ∫ t, |track e p a t - track e p b t| ∂time ≤ κ := by
  obtain ⟨J, θ, hθ, H⟩ := close_of_exp (μ := time) hκ
  refine ⟨J, fun w hw => ?_⟩
  set τ := θ * Real.exp (-J) with hτ
  have τ0 : 0 < τ := by positivity
  set δ := min w (τ * w / 4) with hδ
  have δ0 : 0 < δ := lt_min hw (by positivity)
  have δ1 : δ ≤ w := min_le_left _ _
  have δ2 : δ ≤ τ * w / 4 := min_le_right _ _
  refine ⟨τ * δ / 8, by positivity, fun p hp => ?_⟩
  -- one inequality for all pairs
  have key (a b : Fin (r + 1) × Fin (r + 1)) (ha : a.1 ≠ a.2) (hb : b.1 ≠ b.2) (j : ℕ) (hj : j ≤ J) :
      (∫ t, Real.exp (j * track e p a t) ∂time) - ∫ t, Real.exp (j * track e p b t) ∂time ≤ θ := by
    have h := waves_near he hf sf J hw δ0.le δ1 hp ha hb ⟨j, Nat.lt_succ_of_le hj⟩
    have g (c : Fin (r + 1) × Fin (r + 1)) (hc : c.1 ≠ c.2) : gain (dir (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) (c, ⟨j, Nat.lt_succ_of_le hj⟩)) p =
        Real.exp (-j) * Real.exp j - Real.exp (-j) * ∫ t, Real.exp (j * track e p c t) ∂time := by
      have n : ‖beam e (c, (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (J + 1)))‖ ^ 2 = j := by
        rw [beam, norm_smul, pair_norm he hc, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
      have i : Integrable (fun t => Real.exp (j * track e p c t)) time :=
        Integrable.of_bound ((track_mono p c).measurable.const_mul _).exp.aestronglyMeasurable (Real.exp j) (Eventually.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (Nat.cast_nonneg j) (track_mem he p hc t).2))
      rw [gain_eq, wave_dir _ zero_le_one le_rfl, n, quad_one, pair_norm he hc, intervalIntegral.integral_of_le zero_le_one]
      have q (t : ℝ) : dir (fun a : (Fin (r + 1) × Fin (r + 1)) × Fin (J + 1) => swave (beam e a)) (fun a => cwave (beam e a)) (c, ⟨j, Nat.lt_succ_of_le hj⟩) (p.at' t) = Real.exp (-j) * (Real.exp (j * track e p c t) - 1) := by
        rw [wave_dir _ (at_pos p t) (at_cap p t), n]; rfl
      simp only [q]
      rw [integral_const_mul, integral_sub i (integrable_const _)]
      simp; ring
    rw [g a ha, g b hb] at h
    have k : δ * (Real.exp (-j) * ((∫ t, Real.exp (j * track e p a t) ∂time) - ∫ t, Real.exp (j * track e p b t) ∂time)) ≤ δ * τ := by
      have q : 2 * δ ^ 2 / w ≤ δ * τ / 2 := by
        rw [div_le_iff₀ hw]; nlinarith
      linarith
    have k1 := le_of_mul_le_mul_left k δ0
    have k2 : τ ≤ Real.exp (-j) * θ := by
      rw [hτ, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hj))) hθ.le
    exact le_of_mul_le_mul_left (k1.trans k2) (Real.exp_pos _)
  intro a b ha hb
  exact H _ _ (track_mono p a) (track_mono p b) (track_mem he p ha) (track_mem he p hb) fun j hj => abs_le.mpr ⟨by linarith [key b a hb ha j hj], key a b ha hb j hj⟩
end near

/-! ### From the pairs to the matrix -/

theorem quad_act (x : Ev r) (R : Mt r) : quad x R = ⟪x, act R x⟫ := by
  rw [quad, act, inner_toEuclideanCLM]

/-- **A quadratic form from its values along the pairs.** -/
theorem quad_pairs (h : Simplex r e) {R : Mt r} (hR : R.IsHermitian) (x : Ev r) :
    quad x R = -((r:ℝ) / (r + 1)) * ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * quad (pair e (i, j)) R := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have z : ∑ i, ⟪e i, x⟫ = 0 := by rw [← sum_inner, h.sum, inner_zero_left]
  have res := h.resolve x
  have two : quad x R * ((r + 1 : ℝ) / r) ^ 2 = ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * ⟪e i, act R (e j)⟫ := by
    have : quad (((r + 1 : ℝ) / r) • x) R = ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * ⟪e i, act R (e j)⟫ := by
      rw [← res, quad_act, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [← this, quad_smul_vec]; ring
  have p (i j) : quad (pair e (i, j)) R = (r:ℝ) / (2 * (r + 1)) * (⟪e i, act R (e i)⟫ + ⟪e j, act R (e j)⟫ - 2 * ⟪e i, act R (e j)⟫) := by
    have s : (√(2 * ((r:ℝ) + 1) / r))⁻¹ ^ 2 = (r:ℝ) / (2 * (r + 1)) := by rw [inv_pow, Real.sq_sqrt (by positivity), inv_div]
    have t : ⟪e j, act R (e i)⟫ = ⟪e i, act R (e j)⟫ := by rw [← act_symm hR, real_inner_comm]
    rw [pair, quad_smul_vec, s, quad_act, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, t]; ring
  have a : ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * quad (pair e (i, j)) R = -((r:ℝ) / (r + 1)) * ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * ⟪e i, act R (e j)⟫ := by
    have b : ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * quad (pair e (i, j)) R = (r:ℝ) / (2 * (r + 1)) * ((∑ i, ⟪e i, x⟫ * ⟪e i, act R (e i)⟫) * (∑ j, ⟪e j, x⟫) + (∑ i, ⟪e i, x⟫) * (∑ j, ⟪e j, x⟫ * ⟪e j, act R (e j)⟫) - 2 * ∑ i, ∑ j, ⟪e i, x⟫ * ⟪e j, x⟫ * ⟪e i, act R (e j)⟫) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [p]; ring
    rw [b, z]; field_simp; ring
  rw [a, ← two]; field_simp

/-- The deviation of the pairs from a value. -/
def dev (e : Fin (r + 1) → Ev r) (R : Mt r) (s : ℝ) : ℝ := ∑ a : Fin (r + 1) × Fin (r + 1), if a.1 = a.2 then 0 else |quad (pair e a) R - s|

theorem dev_nonneg (R : Mt r) (s : ℝ) : 0 ≤ dev e R s := Finset.sum_nonneg fun a _ => by split_ifs; exacts [le_rfl, abs_nonneg _]

theorem quad_dev (h : Simplex r e) {R : Mt r} (hR : R.IsHermitian) (s : ℝ) (x : Ev r) : |quad x R - s * ‖x‖ ^ 2| ≤ dev e R s * ‖x‖ ^ 2 := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  have a := quad_pairs h hR x
  have b := quad_pairs h (isHermitian_one (α := ℝ) (n := Fin r)) x
  rw [quad_one] at b
  have c : quad x R - s * ‖x‖ ^ 2 = -((r:ℝ) / (r + 1)) * ∑ a : Fin (r + 1) × Fin (r + 1), ⟪e a.1, x⟫ * ⟪e a.2, x⟫ * (if a.1 = a.2 then 0 else quad (pair e a) R - s) := by
    rw [b, a, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases q : i = j
    · subst q
      have z (R : Mt r) : quad (pair e (i, i)) R = 0 := by rw [pair, sub_self, smul_zero, quad]; simp
      rw [z, z, if_pos rfl]; ring
    · rw [if_neg q, quad_one, pair_norm h q]; ring
  rw [c, abs_mul, abs_neg, abs_of_pos (by positivity)]
  have l : (r:ℝ) / (r + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  refine (mul_le_of_le_one_left (abs_nonneg _) l).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [dev, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have i (k) : |⟪e k, x⟫| ≤ ‖x‖ := by have := abs_real_inner_le_norm (e k) x; rwa [h.norm, one_mul] at this
  rw [abs_mul, abs_mul, mul_comm]
  have k : |⟪e a.1, x⟫| * |⟪e a.2, x⟫| ≤ ‖x‖ ^ 2 := by rw [sq]; exact mul_le_mul (i _) (i _) (abs_nonneg _) (norm_nonneg _)
  split_ifs
  · simp
  · exact mul_le_mul_of_nonneg_left k (abs_nonneg _)

theorem le_of_quad {A B : Mt r} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : ∀ x, quad x A ≤ quad x B) : A ≤ B := by
  rw [← sub_nonneg, nonneg_iff_posSemidef]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun x => ?_
  have := h (toLp 2 x)
  have q : quad (toLp 2 x) (B - A) = star x ⬝ᵥ (B - A) *ᵥ x := by simp [quad]
  rw [← q, quad_sub]; linarith

/-- **The matrix is close to a multiple of the identity.** -/
theorem matrix_dev (h : Simplex r e) {R : Mt r} (hR : R.IsHermitian) (s : ℝ) : (s - dev e R s) • (1 : Mt r) ≤ R ∧ R ≤ (s + dev e R s) • (1 : Mt r) := by
  have q (c : ℝ) (x : Ev r) : quad x (c • (1 : Mt r)) = c * ‖x‖ ^ 2 := by
    rw [← quad_one x]; simp [quad, smul_mulVec]
  have o (c : ℝ) : (c • (1 : Mt r)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  constructor
  · refine le_of_quad (o _) hR fun x => ?_
    have := (abs_le.mp (quad_dev h hR s x)).1; rw [q]; linarith
  · refine le_of_quad hR (o _) fun x => ?_
    have := (abs_le.mp (quad_dev h hR s x)).2; rw [q]; linarith
end GaussianCenters
#print axioms GaussianCenters.same_pairs
#print axioms GaussianCenters.matrix_dev
