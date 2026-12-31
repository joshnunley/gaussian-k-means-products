import FiveFlat
import PursuitGrid
/-! **Scalar paths are enough.** For a potential with the symmetry of the simplex the limit functional is
reached by paths whose values are multiples of the identity. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (at_pos at_cap at_mono)
open scoped Topology MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r}

open scoped Matrix.Norms.L2Operator in
theorem quad_trace {A : Mt r} (h : 0 ≤ A) (x : Ev r) : quad x A ≤ A.trace * ‖x‖ ^ 2 := by
  have a := Matrix.l2_opNorm_mulVec A x
  have b := Projection.Pressure.norm_trace h
  have c := real_inner_le_norm x (toLp 2 (A *ᵥ x.ofLp))
  have q : quad x A = ⟪x, toLp 2 (A *ᵥ x.ofLp)⟫ := by rw [quad_act]; rfl
  have n := norm_nonneg x
  rw [q]
  calc _ ≤ ‖x‖ * (A.trace * ‖x‖) := c.trans (mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_right b n)) n)
    _ = _ := by ring

theorem scalar_herm (c : ℝ) : (c • (1 : Mt r)).IsHermitian := by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
theorem quad_scalar (c : ℝ) (x : Ev r) : quad x (c • (1 : Mt r)) = c * ‖x‖ ^ 2 := by rw [← quad_one x]; simp [quad, smul_mulVec]
theorem scalar_mono {a b : ℝ} (h : a ≤ b) : a • (1 : Mt r) ≤ b • 1 := le_of_quad (scalar_herm _) (scalar_herm _) fun x => by
  rw [quad_scalar, quad_scalar]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- A linear function of the matrix of the cost at zero. -/
theorem linear_room (c : Mt r →ₗ[ℝ] ℝ) (p : Path r) : c (D p 0) = c 1 - ∫ t, c (p.at' t) ∂time := by
  have e0 : D p 0 = 1 - ∑ j ∈ Finset.range (p.l + 1), (1 - p.tm j) • p.jump j := by
    rw [D, Path.E]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [if_pos le_rfl, p.tm_zero, sub_zero]
    · rw [if_neg (by omega)]
  have e1 (t : ℝ) : c (p.at' t) = ∑ j, (if p.s j ≤ t then (1:ℝ) else 0) * c (p.inc j) := by
    rw [Path.at', map_sum]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [e0, map_sub, map_sum, ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [e1]
  rw [intervalIntegral.integral_finsetSum fun j _ => (after_int _).mul_const _, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_mul_const, Path.part_int (p.below j).le zero_le_one, max_eq_right (by rw [← p.start]; exact p.increasing.monotone (Fin.zero_le j)), map_smul, smul_eq_mul, tm_fin, jump_fin]

/-- The deviation of a quadratic form from the mean of the diagonal. -/
def tilt (x : Ev r) : Mt r →ₗ[ℝ] ℝ where
  toFun R := quad x R - avg R * ‖x‖ ^ 2
  map_add' R S := by rw [quad_add]; simp only [avg, trace_add, add_div]; ring
  map_smul' a R := by
    have : quad x (a • R) = a * quad x R := by simp [quad, smul_mulVec]
    rw [this, avg_smul, RingHom.id_apply, smul_eq_mul]; ring

theorem tilt_one (hr : 0 < r) (x : Ev r) : tilt x 1 = 0 := by
  change quad x 1 - avg 1 * ‖x‖ ^ 2 = 0
  rw [quad_one, avg_one hr]; ring

theorem avg_dev (h : Simplex r e) {R : Mt r} (hR : R.IsHermitian) (s : ℝ) : |avg R - s| ≤ dev e R s := by
  obtain ⟨a, b⟩ := matrix_dev h hR s
  have a' := avg_mono a
  have b' := avg_mono b
  rw [avg_smul, avg_one h.pos, mul_one] at a' b'
  rw [abs_le]; constructor <;> linarith

theorem tilt_dev (h : Simplex r e) {R : Mt r} (hR : R.IsHermitian) (s : ℝ) (x : Ev r) : |tilt x R| ≤ 2 * dev e R s * ‖x‖ ^ 2 := by
  have a := abs_le.mp (quad_dev h hR s x)
  have b := mul_le_mul_of_nonneg_right (abs_le.mp (avg_dev h hR s)).1 (sq_nonneg ‖x‖)
  have c := mul_le_mul_of_nonneg_right (abs_le.mp (avg_dev h hR s)).2 (sq_nonneg ‖x‖)
  change |quad x R - avg R * ‖x‖ ^ 2| ≤ _
  rw [abs_le]; constructor <;> nlinarith [a.1, a.2]

section near
variable [Nonempty (Fin r)] (he : Simplex r e) (p : Path r)

/-- The deviation of a path from a scalar path over time. -/
def drift (e : Fin (r + 1) → Ev r) (p : Path r) (t : ℝ) : ℝ := dev e (p.at' t) (track e p (0, Fin.last r) t)

theorem at_herm (t : ℝ) : (p.at' t).IsHermitian := (nonneg_iff_posSemidef.mp (at_pos p t)).isHermitian

include he in
theorem drift_int : Integrable (drift e p) time := by
  have n : (0 : Fin (r + 1)) ≠ Fin.last r := by have := he.pos; exact (Fin.ne_of_lt (Fin.lt_def.mpr (by simpa using this)))
  refine integrable_finsetSum _ fun a _ => ?_
  by_cases q : a.1 = a.2
  · simp only [q, if_true]; exact integrable_zero _ _ _
  · simp only [q, if_false]
    refine Integrable.of_bound ((track_mono p a).measurable.sub (track_mono p (0, Fin.last r)).measurable).abs.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
    have a1 := track_mem he p q t
    have a2 := track_mem he p (a := (0, Fin.last r)) n t
    change |(|track e p a t - track e p (0, Fin.last r) t|)| ≤ 1
    rw [abs_abs, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

include he in
theorem drift_le {κ : ℝ} (h0 : 0 ≤ κ) (h : ∀ a b : Fin (r + 1) × Fin (r + 1), a.1 ≠ a.2 → b.1 ≠ b.2 → ∫ t, |track e p a t - track e p b t| ∂time ≤ κ) : ∫ t, drift e p t ∂time ≤ (r + 1) ^ 2 * κ := by
  have n : (0 : Fin (r + 1)) ≠ Fin.last r := by have := he.pos; exact (Fin.ne_of_lt (Fin.lt_def.mpr (by simpa using this)))
  have i (a : Fin (r + 1) × Fin (r + 1)) : Integrable (fun t => if a.1 = a.2 then 0 else |track e p a t - track e p (0, Fin.last r) t|) time := by
    by_cases q : a.1 = a.2
    · simp only [q, if_true]; exact integrable_zero _ _ _
    · simp only [q, if_false]
      refine Integrable.of_bound ((track_mono p a).measurable.sub (track_mono p (0, Fin.last r)).measurable).abs.aestronglyMeasurable 1 (Eventually.of_forall fun t => ?_)
      have a1 := track_mem he p q t
      have a2 := track_mem he p (a := (0, Fin.last r)) n t
      rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  change ∫ t, ∑ a : Fin (r + 1) × Fin (r + 1), (if a.1 = a.2 then 0 else |track e p a t - track e p (0, Fin.last r) t|) ∂time ≤ _
  rw [integral_finsetSum _ fun a _ => i a]
  calc _ ≤ ∑ _a : Fin (r + 1) × Fin (r + 1), κ := Finset.sum_le_sum fun a _ => by
        by_cases q : a.1 = a.2
        · simp only [q, if_true, integral_zero]; exact h0
        · simp only [q, if_false]; exact h a _ q n
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

include he in
/-- The matrix of the cost at zero is nearly scalar. -/
theorem room_near {κ : ℝ} (h : ∫ t, drift e p t ∂time ≤ κ) : (avg (D p 0) - 2 * κ) • (1 : Mt r) ≤ D p 0 ∧ D p 0 ≤ (avg (D p 0) + 2 * κ) • (1 : Mt r) := by
  have q (c : ℝ) (x : Ev r) : quad x (c • (1 : Mt r)) = c * ‖x‖ ^ 2 := by rw [← quad_one x]; simp [quad, smul_mulVec]
  have o (c : ℝ) : (c • (1 : Mt r)).IsHermitian := by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have hD := (D_pos p (Nat.zero_le _)).isHermitian
  have k (x : Ev r) : |quad x (D p 0) - avg (D p 0) * ‖x‖ ^ 2| ≤ 2 * κ * ‖x‖ ^ 2 := by
    have a := linear_room (tilt x) p
    rw [tilt_one he.pos, zero_sub] at a
    change quad x (D p 0) - avg (D p 0) * ‖x‖ ^ 2 = _ at a
    rw [a, abs_neg]
    have b := norm_integral_le_of_norm_le (((drift_int he p).const_mul 2).mul_const (‖x‖ ^ 2)) (f := fun t => tilt x (p.at' t)) (Eventually.of_forall fun t => tilt_dev he (at_herm p t) (track e p (0, Fin.last r) t) x)
    rw [Real.norm_eq_abs, integral_mul_const, integral_const_mul] at b
    exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two) (sq_nonneg _))
  constructor
  · refine le_of_quad (o _) hD fun x => ?_
    rw [q]; have := (abs_le.mp (k x)).1; linarith
  · refine le_of_quad hD (o _) fun x => ?_
    rw [q]; have := (abs_le.mp (k x)).2; linarith

theorem smul_one_inv {c : ℝ} (hc : c ≠ 0) : (c • (1 : Mt r))⁻¹ = c⁻¹ • 1 := inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, mul_one])

include he in
/-- **The cost of the joined scalar path.** -/
theorem near_A (i i2 : Fin (p.l + 1)) (hi : 0 < i) (h2 : p.s i2 = 1 / 2) {κ H : ℝ} (hd : ∫ t, drift e p t ∂time ≤ κ) (hH : 4 * p.A + 4 * r ≤ H) (H0 : 0 < H) (hκ : κ ≤ 1 / (4 * H)) (k0 : 0 ≤ κ) :
    2 * (level he.pos (join p i hi)).A ≤ 2 * p.A + 2 * r * H ^ 2 * κ + 4 * r * H * κ / p.s i := by
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have S0 := s_pos p i hi
  have hi' : 0 < (i:ℕ) := Fin.lt_def.mp hi
  have il : (i:ℕ) ≤ p.l := Nat.lt_succ_iff.mp i.2
  set P := join p i hi with hP
  have d (j : ℕ) (hj : j < i) : D P j = D p 0 := by rw [hP, join_D p i hi (by omega), if_pos hj]
  have a := level_A he.pos P hi' il S0 (by rw [hP, join_tm, tm_fin]) fun j hj => by rw [d j hj, d 0 hi']
  rw [d 0 hi', show P.q 0 = front p i from if_pos hi] at a
  have D0 := D_pos p (Nat.zero_le _)
  obtain ⟨n1, n2⟩ := room_near he p hd
  set c := avg (D p 0) with hc
  -- the lower bound for the room
  have low := (room_low p i2 h2).trans hH
  have c1 : 1 / H ≤ c := by
    have t1 : (D p 0)⁻¹ ≤ H • 1 := by
      refine le_of_quad D0.inv.isHermitian (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]) fun x => ?_
      have q : quad x (H • (1 : Mt r)) = H * ‖x‖ ^ 2 := by rw [← quad_one x]; simp [quad, smul_mulVec]
      rw [q]
      exact (quad_trace (nonneg_iff_posSemidef.mpr D0.inv.posSemidef) x).trans (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    have t2 := Projection.Scale.inv_mono D0.inv t1
    rw [nonsing_inv_nonsing_inv _ D0.det_pos.ne'.isUnit, smul_one_inv H0.ne'] at t2
    have := avg_mono t2
    rwa [avg_smul, avg_one he.pos, mul_one, ← one_div] at this
  have H1 : 0 < 1 / H := by positivity
  have c0 : 0 < c := H1.trans_le c1
  have k1 : 2 * κ ≤ c / 2 := by
    have : 2 * κ ≤ 1 / H / 2 := by calc 2 * κ ≤ 2 * (1 / (4 * H)) := by linarith
        _ = _ := by field_simp; norm_num
    linarith
  have c2 : 0 < c - 2 * κ := by linarith
  have ci : c⁻¹ ≤ H := by rw [← one_div, div_le_iff₀ c0]; rw [div_le_iff₀ H0] at c1; linarith
  -- the front term
  have f0 := front_psd p i hi
  have f1 : (front p i).trace ≤ r := by
    have a1 : front p i ≤ 1 := (sub_nonneg.mp (nonneg_iff_posSemidef.mpr (front_le p i hi (Fin.le_last i)))).trans (sub_nonneg.mp (nonneg_iff_posSemidef.mpr p.last.posSemidef))
    have := trace_nonneg' (sub_nonneg.mpr a1)
    rw [trace_sub, trace_one, Fintype.card_fin] at this; linarith
  have e1 : r * avg (front p i) / c - ((D p 0)⁻¹ * front p i).trace ≤ 2 * r * H ^ 2 * κ := by
    have cp : 0 < c + 2 * κ := by linarith
    have i1 := Projection.Scale.inv_mono D0 n2
    rw [smul_one_inv cp.ne'] at i1
    have t1 := trace_mul_nonneg (nonneg_iff_posSemidef.mp (sub_nonneg.mpr i1)) f0
    rw [Matrix.sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul] at t1
    rw [← avg_trace he.pos]
    have g0 : 0 ≤ (front p i).trace := f0.trace_nonneg
    have d1 : c⁻¹ - (c + 2 * κ)⁻¹ ≤ H ^ 2 * (2 * κ) := by
      have : c⁻¹ - (c + 2 * κ)⁻¹ = c⁻¹ * (c + 2 * κ)⁻¹ * (2 * κ) := by field_simp; ring
      rw [this]
      have i2 : (c + 2 * κ)⁻¹ ≤ H := (inv_anti₀ c0 (by linarith)).trans ci
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      rw [sq]; exact mul_le_mul ci i2 (inv_nonneg.mpr cp.le) H0.le
    have d2 : (c⁻¹ - (c + 2 * κ)⁻¹) * (front p i).trace ≤ H ^ 2 * (2 * κ) * r := mul_le_mul d1 f1 g0 (by positivity)
    rw [div_eq_inv_mul]; linarith
  -- the log determinant term
  have e2 : ld (level he.pos P) 0 - ld P 0 ≤ 4 * r * H * κ := by
    rw [level_ld he.pos P (Nat.zero_le _), ld, d 0 hi', ← hc]
    have g := logdet_rise (X := (c - 2 * κ) • (1 : Mt r)) (Y := D p 0 - (c - 2 * κ) • 1) (D := D p 0) (PosDef.one.smul c2) (nonneg_iff_posSemidef.mp (sub_nonneg.mpr n1)) (by rw [add_sub_cancel])
    have g' := trace_mul_nonneg D0.inv.posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr n1))
    rw [add_sub_cancel, Path.log_det_smul c2 PosDef.one, det_one, Real.log_one, add_zero] at g
    have l : Real.log c - Real.log (c - 2 * κ) ≤ 4 * H * κ := by
      rw [← Real.log_div c0.ne' c2.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos c0 c2)).trans ?_
      have : c / (c - 2 * κ) - 1 = 2 * κ * (c - 2 * κ)⁻¹ := by field_simp; ring
      rw [this]
      have i2 : (c - 2 * κ)⁻¹ ≤ 2 * H := by
        have : (c - 2 * κ)⁻¹ ≤ (c / 2)⁻¹ := inv_anti₀ (by linarith) (by linarith)
        rw [inv_div, div_eq_mul_inv] at this; linarith
      calc _ ≤ 2 * κ * (2 * H) := mul_le_mul_of_nonneg_left i2 (by linarith)
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left l r0
    linarith
  have e3 := div_le_div_of_nonneg_right e2 S0.le
  have e4 := join_A p i hi
  linarith

theorem level_close {c : Mt r → ℝ} {K : ℝ} (hc : Reg c K) {q : Mt r} (h0 : 0 ≤ q) (h1 : q ≤ 1) {s E : ℝ} (hE : dev e q s ≤ E) (he : Simplex r e) : |c q - c (avg q • 1)| ≤ 2 * r * K * E := by
  have hq := (nonneg_iff_posSemidef.mp h0).isHermitian
  have E0 : 0 ≤ E := (dev_nonneg _ _).trans hE
  have a0 := avg_nonneg h0
  have a1 : avg q ≤ 1 := by have := avg_mono h1; rwa [avg_one he.pos] at this
  have ad := abs_le.mp ((avg_dev he hq s).trans hE)
  obtain ⟨m1, -⟩ := matrix_dev he hq s
  set z := max 0 (avg q - 2 * E) with hz
  have z0 : 0 ≤ z := le_max_left _ _
  have za : z ≤ avg q := max_le a0 (by linarith)
  have zs : (0 : Mt r) ≤ z • 1 := smul_nonneg z0 zero_le_one
  have zq : z • (1 : Mt r) ≤ q := by
    rcases max_choice 0 (avg q - 2 * E) with h | h
    · rw [hz, h, zero_smul]; exact h0
    · rw [hz, h]; exact (scalar_mono (by linarith [ad.1, ad.2])).trans m1
  have u1 := hc.up _ _ zs zq h1
  have u2 := hc.up _ _ zs (scalar_mono za) (by have := scalar_mono (r := r) a1; rwa [one_smul] at this)
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have t1 : (q - z • (1 : Mt r)).trace = r * (avg q - z) := by rw [avg_trace he.pos, avg_sub, avg_smul, avg_one he.pos, mul_one]
  have t2 : (avg q • (1 : Mt r) - z • (1 : Mt r)).trace = r * (avg q - z) := by rw [avg_trace he.pos, avg_sub, avg_smul, avg_smul, avg_one he.pos, mul_one, mul_one]
  have t3 : avg q - z ≤ 2 * E := by have := le_max_right 0 (avg q - 2 * E); linarith
  have t4 : K * (r * (avg q - z)) ≤ 2 * r * K * E := by
    calc _ ≤ K * (r * (2 * E)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t3 r0) hc.nonneg
      _ = _ := by ring
  rw [t1] at u1; rw [t2] at u2
  rw [abs_le]; constructor <;> linarith [u1.1, u1.2, u2.1, u2.2]

/-- **The gain of the joined scalar path.** -/
theorem near_gain {c : Mt r → ℝ} {K : ℝ} (hc : Reg c K) (i : Fin (p.l + 1)) (hi : 0 < i) {κ : ℝ} (hd : ∫ t, drift e p t ∂time ≤ κ) :
    gain c (level he.pos (join p i hi)) ≤ gain c p + 2 * K * p.s i + 2 * r * K * κ := by
  set P := level he.pos (join p i hi)
  have S0 := s_pos p i hi
  have S1 := (p.below i).le
  have K0 := hc.nonneg
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have i1 := along_int c p
  have i2 := along_int c P
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at i1 i2
  rw [gain_eq, gain_eq, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have b : ∫ t, (c (p.at' t) - c (P.at' t)) ∂time ≤ ∫ t, ((Iio (p.s i)).indicator (fun _ => 2 * K) t + 2 * r * K * drift e p t) ∂time := by
    refine integral_mono_ae (i1.sub i2) (((integrable_const _).indicator measurableSet_Iio).add ((drift_int he p).const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have dn : 0 ≤ drift e p t := dev_nonneg _ _
    have dk : 0 ≤ 2 * r * K * drift e p t := by positivity
    by_cases h : t < p.s i
    · simp only [indicator_of_mem (show t ∈ Iio (p.s i) from h)]
      have a1 := (abs_le.mp (hc.cap _ (at_pos p t) (at_cap p t))).2
      have a2 := (abs_le.mp (hc.cap _ (at_pos P t) (at_cap P t))).1
      linarith
    · simp only [indicator_of_notMem (show t ∉ Iio (p.s i) from h), zero_add]
      have q : P.at' t = avg (p.at' t) • 1 := by rw [level_at he.pos _ ht.1.le, join_after p i hi (not_lt.mp h)]
      rw [q]
      exact (le_abs_self _).trans (level_close hc (at_pos p t) (at_cap p t) le_rfl he)
  rw [integral_sub i1 i2, integral_add ((integrable_const _).indicator measurableSet_Iio) ((drift_int he p).const_mul _), integral_const_mul, integral_indicator measurableSet_Iio] at b
  have v : ∫ _ in Iio (p.s i), 2 * K ∂time = 2 * K * p.s i := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    have e : Iio (p.s i) ∩ Ioc 0 1 = Ioo 0 (p.s i) := by
      ext t; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]; constructor
      · rintro ⟨a, b, -⟩; exact ⟨b, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, a, b.le.trans S1⟩
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, e, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal S0.le]
  rw [v] at b
  have := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * r * K by positivity)
  linarith
end near
end GaussianCenters
#print axioms GaussianCenters.near_A
#print axioms GaussianCenters.near_gain
