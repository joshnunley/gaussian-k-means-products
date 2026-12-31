import FiveCourse
/-! **Proposition 5, part (3)**: every fixed feasible list is realized by products. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open Access.Exposure (noise gmat fill stair)
open scoped Topology ENNReal NNReal RealInnerProductSpace MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {n d r p : ℕ} {e : Fin (r + 1) → Ev r} {Y : Type} [MeasurableSpace Y]

section event
variable (h : Simplex r e) (σ σ' : ℝ) (v z c : ℕ → Ev r) (s : ℕ → ℝ) (w : Y → Ev r) (N : Y → ℕ → ℝ)

/-- The soft predictions of a list. -/
def soften (h : Simplex r e) (σ : ℝ) (v : ℕ → Ev r) (j : ℕ) : Ev r → Ev r := peek h σ (gram v (Finset.range j))

/-- The variables of the plan on one row. -/
def beat (j : ℕ) (q : Y × (Fin p → ℝ)) : ℝ := die (soften h σ v) v z c s w N j q.1 (pick q.2)

/-- All means over the rows are close to their expectations. -/
structure Calm (ν : Measure Y) (x ε₁ : ℝ) (ω : Fin n → Y) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) : Prop where
  c1 : ∀ i < p, ∀ j < p, |∑ l, beat h σ v z c s w N i (lane p (ω, ξ) l) * beat h σ v z c s w N j (lane p (ω, ξ) l) - n * ∫ q, beat (p := p) h σ v z c s w N i q * beat h σ v z c s w N j q ∂ν.prod (gauss (Fin p))| ≤ n * x
  c2 : ∀ k < p, |∑ l, beat h σ v z c s w N k (lane p (ω, ξ) l) * (⟪v k, win e (head v p (pick (lane p (ω, ξ) l).2))⟫ + ⟪v k, w (lane p (ω, ξ) l).1⟫) - n * ∫ q : Y × (Fin p → ℝ), beat h σ v z c s w N k q * (⟪v k, win e (head v p (pick q.2))⟫ + ⟪v k, w q.1⟫) ∂ν.prod (gauss (Fin p))| ≤ n * x
  c3 : ∑ l, blur h σ' (head v p (pick (lane p (ω, ξ) l).2)) ≤ n * ε₁
  c4 : ∀ k < p, |∑ l, pick (lane p (ω, ξ) l).2 k * ⟪v k, w (lane p (ω, ξ) l).1⟫| ≤ x * √((n:ℝ) * d)

variable {h σ σ' v z c s w N}

theorem beat_wish (ω : Fin n → Y) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) {j : ℕ} (hj : j ≤ p) (l : Fin n) : wish (soften h σ v) v z c s w N ω ξ j l = (√(n:ℝ))⁻¹ * beat h σ v z c s w N j (lane p (ω, ξ) l) := by
  unfold wish beat
  congr 1
  exact die_congr _ v z c s w N rfl (fun i hi => by simp [pick, lane, hi.trans_le hj]) fun _ _ => rfl

theorem head_tally (vz : ∀ k, p ≤ k → v k = 0) {M : ℕ} (hM : p ≤ M) (ω : Fin n → Y) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (l : Fin n) : tally v (Finset.range M) ξ l = head v p (pick (lane p (ω, ξ) l).2) := by
  unfold tally head
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hM) fun k _ hk => by rw [vz k (not_lt.mp fun l => hk (Finset.mem_range.mpr l)), smul_zero]]
  exact Finset.sum_congr rfl fun k hk => by simp [pick, lane, Finset.mem_range.mp hk]

/-- **One run of the plan**, on the good events. -/
theorem onstage {ν : Measure Y} {L : Mt r} {β : ℝ} (hw : Seeds ν w N L β) (β0 : 0 ≤ β) (hσ : 0 < σ) (hσ' : 0 < σ') (n0 : 0 < n) (d0 : 0 < d)
    (vz : ∀ k, p ≤ k → v k = 0) (hv : gram v (Finset.range p) = 1) (hm : ∀ j, Measurable fun q : Y × (ℕ → ℝ) => die (soften h σ v) v z c s w N j q.1 q.2)
    {M : ℕ} (hM : p ≤ M) {t x ε₁ θ : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 12) (x0 : 0 ≤ x) (x1 : (8 * p + 8 : ℝ) ^ p * (2 * x) ≤ 1 / 2) (θ0 : 0 ≤ θ)
    (i1 : ∀ i < p, ∀ j < p, |∫ q, beat (p := p) h σ v z c s w N i q * beat h σ v z c s w N j q ∂ν.prod (gauss (Fin p)) - if i = j then 1 else 0| ≤ x)
    (i2 : ∀ k < p, |∫ q : Y × (Fin p → ℝ), beat h σ v z c s w N k q * (⟪v k, win e (head v p (pick q.2))⟫ + ⟪v k, w q.1⟫) ∂ν.prod (gauss (Fin p)) - ⟪v k, z k⟫| ≤ x * ‖v k‖)
    (small : ∀ j < p, grip v z c ((r + 1) * (2 / σ)) j * (p * (9 * √((d:ℝ) / n))) ≤ 2 * x) {K : ℝ} (hK : K = (r + 1) * (2 / σ') * (9 * ∑ k ∈ Finset.range p, ‖v k‖) * √((d:ℝ) / n)) (K1 : 6 * ε₁ + 4 * K + 4 * K ^ 2 ≤ θ ^ 2)
    {ω : Fin n → Y} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} (cl : Calm (p := p) h σ σ' v z c s w N ν x ε₁ ω ξ)
    (g1 : ∀ k < M, Expose.lft ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ k ≠ 0 → |Expose.len ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ k - √d| ≤ 3 * t * √d)
    (g2 : ∀ a : ℕ → ℝ, stair (Expose.lft ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ) (fun k => (ξ k).2) M a ⬝ᵥ stair (Expose.lft ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ) (fun k => (ξ k).2) M a ≤ 48 * t ^ 2 * d / n * n * ∑ i ∈ Finset.range M, a i ^ 2)
    {s₀ : ℝ} (F : ∀ u : ℕ → Ev r, gram u (Finset.range M) = 1 → (∀ i, Expose.rgt ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ i = 0 → u i = 0) →
      Faithful e d M (Expose.lft ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ) (rows ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ M u) u s₀ 1) (X : Matrix (Fin n) (Fin d) ℝ) :
    |scored e w ω (fill (Expose.sim ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ M) X) (((guide (soften h σ v) v z c s w N hm n).follow p (deliver v p) (deliver_meas v p)).result (2 * p) ω (fill (Expose.sim ((guide (soften h σ v) v z c s w N hm n).query d ω) ξ M) X)) - tale p v z| ≤
      s₀ + ∑ k ∈ Finset.range p, (((8 * p + 8 : ℝ) ^ p * (2 * x) + 2 * θ + (3 * t + (8 * p + 8 : ℝ) ^ p * (2 * x) + 7 * t) * β) * ‖v k‖ + 2 * (x * (1 + ∑ k ∈ Finset.range p, ‖v k‖))) := by
  set g := guide (soften h σ v) v z c s w N hm n with hg
  set q := g.query d ω with hq
  have n1 : (0:ℝ) < n := Nat.cast_pos.mpr n0
  have d1 : (0:ℝ) < d := Nat.cast_pos.mpr d0
  have sn : 0 < √(n:ℝ) := Real.sqrt_pos.mpr n1
  have sd : 0 < √(d:ℝ) := Real.sqrt_pos.mpr d1
  have sq2 : (√(n:ℝ))⁻¹ * (√(n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt n1.le]
  -- the removed parts
  have cb (k) (hk : k < p) : mag (comb q ξ k) ≤ 7 * t * √d := by
    refine mag_le (by positivity) ?_
    have a := g2 fun i => if i = k then 1 else 0
    have kM := hk.trans_le hM
    have e1 : stair (Expose.lft q ξ) (fun k => (ξ k).2) M (fun i => if i = k then 1 else 0) = comb q ξ k := by
      unfold stair comb
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hi; simp [hi]
      · exact fun h => absurd (Finset.mem_range.mpr kM) h
    rw [e1, mag_dot, div_mul_cancel₀ _ n1.ne', Finset.sum_eq_single k (fun i _ hi => by simp [hi]) fun h => absurd (Finset.mem_range.mpr kM) h] at a
    rw [← mag_sq, mul_pow, Real.sq_sqrt d1.le]
    simp only [if_true] at a
    nlinarith [mul_nonneg (sq_nonneg t) d1.le]
  have wd (i j : ℕ) (hi : i < p) (hj : j < p) : wish (soften h σ v) v z c s w N ω ξ i ⬝ᵥ wish (soften h σ v) v z c s w N ω ξ j = (n:ℝ)⁻¹ * ∑ l, beat h σ v z c s w N i (lane p (ω, ξ) l) * beat h σ v z c s w N j (lane p (ω, ξ) l) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [beat_wish ω ξ hi.le, beat_wish ω ξ hj.le, ← sq2]; ring
  have avg {S I : ℝ} (hS : |S - n * I| ≤ n * x) : |(n:ℝ)⁻¹ * S - I| ≤ x := by
    have : (n:ℝ)⁻¹ * S - I = (n:ℝ)⁻¹ * (S - n * I) := by field_simp
    rw [this, abs_mul, abs_of_pos (inv_pos.mpr n1), inv_mul_le_iff₀ n1]; exact hS
  have st := steady (p := p) hm ω ξ n0 d0 (Λ := (r + 1) * (2 / σ)) (by positivity) (fun j x y => peek_lip h hσ _ x y) (τ := 3 * t) (η := 2 * x) (by linarith) (by positivity) x1
    (fun k hk => g1 k (hk.trans_le hM)) (fun k hk => (cb k hk).trans (mul_le_mul_of_nonneg_right (by linarith) sd.le)) (fun i hi j hj => by
      rw [wd i j hi hj]
      have a := avg (cl.c1 i hi j hj)
      have b := i1 i hi j hj
      have := (abs_sub_le _ _ _).trans (add_le_add a b)
      linarith) small
  have r0 (k) (hk : k < p) : Expose.rgt q ξ k ≠ 0 := (st k hk).1
  have vr (i) (hi : Expose.rgt q ξ i = 0) : v i = 0 := vz i (not_lt.mp fun l => r0 i l hi)
  have vM : gram v (Finset.range M) = 1 := by
    rw [← hv]
    unfold gram
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hM) fun k _ hk => ?_).symm
    rw [vz k (not_lt.mp fun l => hk (Finset.mem_range.mpr l))]
    ext i j; simp [vecMulVec]
  have fa := (F v vM vr).1
  -- the score of the returned frame
  have im := deliver_fill (d := d) (ξ := ξ) g ω hM hv vz r0 X
  have sc : scored e w ω (fill (Expose.sim q ξ M) X) ((g.follow p (deliver v p) (deliver_meas v p)).result (2 * p) ω (fill (Expose.sim q ξ M) X)) = (√((n:ℝ) * d))⁻¹ * ∑ l, (top e (rows q ξ M v l) + ⟪w (ω l), rows q ξ M v l⟫ - mean (top e)) := by
    unfold scored
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [im l]
  rw [sc]
  have V0 : 0 ≤ ∑ k ∈ Finset.range p, ‖v k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have Vk {k} (hk : k < p) : ‖v k‖ ≤ ∑ k ∈ Finset.range p, ‖v k‖ := Finset.single_le_sum (f := fun k => ‖v k‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
  have mv : ∑ l, ‖rows q ξ M v l - tally v (Finset.range M) ξ l‖ ^ 2 ≤ d * (9 * ∑ k ∈ Finset.range p, ‖v k‖) ^ 2 := by
    have e1 (l) : rows q ξ M v l - tally v (Finset.range M) ξ l = ∑ k ∈ Finset.range p, (Expose.img q ξ k - (ξ k).2) l • v k := by
      unfold rows tally
      rw [← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.range_subset_range.mpr hM) fun k _ hk => by rw [vz k (not_lt.mp fun l => hk (Finset.mem_range.mpr l)), smul_zero, smul_zero, sub_zero]]
      exact Finset.sum_congr rfl fun k _ => by rw [Pi.sub_apply, sub_smul]
    simp only [e1]
    refine (fold_mag _ _ _).trans ?_
    have : (d:ℝ) * (9 * ∑ k ∈ Finset.range p, ‖v k‖) ^ 2 = (∑ k ∈ Finset.range p, 9 * √d * ‖v k‖) ^ 2 := by
      rw [← Finset.mul_sum, mul_pow, mul_pow, mul_pow, Real.sq_sqrt d1.le]; ring
    rw [this]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => mul_nonneg (mag_nonneg _) (norm_nonneg _)) (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (st k (Finset.mem_range.mp hk)).2.2.2 (norm_nonneg _)) 2
  have bl : ∑ l, blur h σ' (tally v (Finset.range M) ξ l) ≤ n * ε₁ := by
    refine (Finset.sum_congr rfl fun l _ => ?_).trans_le cl.c3
    rw [head_tally vz hM ω ξ l]
  have wm := (win_moves h n0 hσ' rfl (by positivity : 0 ≤ 9 * ∑ k ∈ Finset.range p, ‖v k‖) mv bl).2
  rw [← hK] at wm
  refine perform h n0 d0 hM vz (q := q) (ξ := ξ) (W := fun l => w (ω l)) (u := fun k => wish (soften h σ v) v z c s w N ω ξ k) (α := (8 * p + 8 : ℝ) ^ p * (2 * x)) (β := β) (τ := 3 * t) (κ := 7 * t) (θ := θ) (η := x * (1 + ∑ k ∈ Finset.range p, ‖v k‖))
    (by positivity) (by linarith) (by positivity) (by positivity) β0 θ0 (fun l => hw.bw _) fa (fun k hk => ⟨(st k hk).1, (st k hk).2.1, (st k hk).2.2.1⟩) (fun k hk => g1 k (hk.trans_le hM) (st k hk).2.1) cb (wm.trans (mul_le_mul_of_nonneg_left K1 n1.le)) (fun k hk => ?_) fun k hk => ?_
  · have a := cl.c4 k hk
    have e1 : (ξ k).2 ⬝ᵥ (fun l => ⟪v k, w (ω l)⟫) = ∑ l, pick (lane p (ω, ξ) l).2 k * ⟪v k, w (lane p (ω, ξ) l).1⟫ := Finset.sum_congr rfl fun l _ => by simp [pick, lane, hk]
    have s0 : 0 < √((n:ℝ) * d) := Real.sqrt_pos.mpr (mul_pos n1 d1)
    rw [e1, abs_mul, abs_of_pos (inv_pos.mpr s0), inv_mul_le_iff₀ s0]
    refine a.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right x0 (by linarith)) s0.le
  · have e1 : (√(n:ℝ))⁻¹ * (wish (soften h σ v) v z c s w N ω ξ k ⬝ᵥ fun l => ⟪v k, win e (tally v (Finset.range M) ξ l)⟫ + ⟪v k, w (ω l)⟫) =
        (n:ℝ)⁻¹ * ∑ l, beat h σ v z c s w N k (lane p (ω, ξ) l) * (⟪v k, win e (head v p (pick (lane p (ω, ξ) l).2))⟫ + ⟪v k, w (lane p (ω, ξ) l).1⟫) := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [beat_wish ω ξ hk.le, ← sq2, head_tally vz hM ω ξ l]
      change _ = (√(n:ℝ))⁻¹ * (√(n:ℝ))⁻¹ * (_ * (_ + ⟪v k, w (ω l)⟫)); ring
    rw [e1]
    refine (abs_sub_le _ _ _).trans ((add_le_add (avg (cl.c2 k hk)) (i2 k hk)).trans ?_)
    rw [mul_add, mul_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Vk hk) x0) _
end event
end GaussianCenters
#print axioms GaussianCenters.onstage
