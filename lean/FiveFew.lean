import FiveLarge
/-! **A fixed number of products falls short**, for every number of centers. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr gauss)
open scoped Topology ENNReal NNReal MatrixOrder RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {e : Fin (r + 1) → Ev r} {p : ℕ}

theorem win_tends (h : Simplex r e) {x : Ev r} (hx : ∃ i, First e i x ∧ 0 < lead h i x) {y : ℕ → Ev r} (hy : Tendsto y atTop (𝓝 x)) : Tendsto (fun n => win e (y n)) atTop (𝓝 (win e x)) := by
  obtain ⟨i, hi, l⟩ := hx
  have c : Continuous (lead h i) := (LipschitzWith.of_dist_le_mul (K := 2) fun x y => by rw [Real.dist_eq, dist_eq_norm]; exact lead_lip h i x y).continuous
  have ev := ((c.tendsto x).comp hy).eventually_const_lt l
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ev] with n hn
  obtain ⟨j, hj⟩ := first_exists (e := e) (y n)
  have : j = i := by by_contra c; exact absurd (lead_other h hj (Ne.symm c)) (not_le.mpr hn)
  rw [win_first hi, win_first hj, this]

theorem free_ae (h : Simplex r e) {v : ℕ → Ev r} (hv : gram v (Finset.range p) = 1) {j : ℕ} (hj : j ≤ p) : ∀ᵐ g ∂gauss (Fin p), ∀ᵐ g' ∂gauss (Fin p),
    ∃ i, First e i (∑ k ∈ Finset.range j, pick g k • v k + ∑ k ∈ Finset.Ico j p, pick g' k • v k) ∧ 0 < lead h i (∑ k ∈ Finset.range j, pick g k • v k + ∑ k ∈ Finset.Ico j p, pick g' k • v k) := by
  have m1 := pick_meas (p := p) v (Finset.range j)
  have m2 := pick_meas (p := p) v (Finset.Ico j p)
  have l1 := pick_law v (p := p) (Finset.range_subset_range.mpr hj)
  have l2 := pick_law v (p := p) (K := Finset.Ico j p) fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have l : ((gauss (Fin p)).prod (gauss (Fin p))).map (fun q => ∑ k ∈ Finset.range j, pick q.1 k • v k + ∑ k ∈ Finset.Ico j p, pick q.2 k • v k) = gau (1 : Mt r) := by
    have c := gau_conv (gram_pos v (Finset.range j)) (gram_pos v (Finset.Ico j p))
    rw [gram_split v hj hv, add_sub_cancel, ← gram_split v hj hv, ← l1, ← l2, Measure.conv, Measure.map_prod_map _ _ m1 m2, Measure.map_map (by fun_prop) (m1.prodMap m2)] at c
    exact c
  have u := win_unique h
  rw [← l] at u
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map ((m1.comp measurable_fst).add (m2.comp measurable_snd)).aemeasurable u)

variable {v : ℕ → Ev r} {vn : ℕ → ℕ → Ev r}

theorem mix_tends (hvn : ∀ k, Tendsto (fun n => vn n k) atTop (𝓝 (v k))) (K : Finset ℕ) (g : Fin p → ℝ) : Tendsto (fun n => ∑ k ∈ K, pick g k • vn n k) atTop (𝓝 (∑ k ∈ K, pick g k • v k)) :=
  tendsto_finsetSum _ fun k _ => (hvn k).const_smul _

theorem glance_norm (h : Simplex r e) (j : ℕ) (v : ℕ → Ev r) (g : Fin p → ℝ) : ‖glance e p j v g‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := gauss (Fin p)) (f := fun g' => win e (∑ k ∈ Finset.range j, pick g k • v k + ∑ k ∈ Finset.Ico j p, pick g' k • v k)) (C := 1) (Eventually.of_forall fun x => (win_norm h _).le)
  rw [probReal_univ, mul_one] at this; exact this

theorem glance_row (v : ℕ → Ev r) (j : ℕ) : Measurable fun g : Fin p → ℝ => glance e p j v g := by
  have a := glance_meas (e := e) (p := p) (α := Unit) (v := fun _ => v) (fun _ => measurable_const) j
  have b : Measurable fun g : Fin p → ℝ => ((), g) := measurable_prodMk_left
  have c := a.comp b
  simp only [Function.comp_def] at c
  exact c

theorem outlook_tends (h : Simplex r e) (hv : gram v (Finset.range p) = 1) (hvn : ∀ k, Tendsto (fun n => vn n k) atTop (𝓝 (v k))) {j : ℕ} (hj : j ≤ p) :
    Tendsto (fun n => outlook e p j (vn n)) atTop (𝓝 (outlook e p j v)) := by
  have g1 : ∀ᵐ g ∂gauss (Fin p), Tendsto (fun n => glance e p j (vn n) g) atTop (𝓝 (glance e p j v g)) := by
    filter_upwards [free_ae h hv hj] with g hg
    change Tendsto (fun n => ∫ g', win e (∑ k ∈ Finset.range j, pick g k • vn n k + ∑ k ∈ Finset.Ico j p, pick g' k • vn n k) ∂gauss (Fin p)) atTop (𝓝 (∫ g', win e (∑ k ∈ Finset.range j, pick g k • v k + ∑ k ∈ Finset.Ico j p, pick g' k • v k) ∂gauss (Fin p)))
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun x => (win_norm h _).le) ?_
    · exact (win_meas.comp (measurable_const.add (pick_meas (vn n) _))).aestronglyMeasurable
    · filter_upwards [hg] with g' hg'
      exact win_tends h hg' ((mix_tends hvn _ g).add (mix_tends hvn _ g'))
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  have co (a : Fin r) : Continuous fun x : Ev r => x a := (EuclideanSpace.proj (𝕜 := ℝ) a).continuous
  have mg (n) (a : Fin r) : Measurable fun g : Fin p → ℝ => glance e p j (vn n) g a := (co a).measurable.comp (glance_row (vn n) j)
  change Tendsto (fun n => ∫ g, glance e p j (vn n) g a * glance e p j (vn n) g b ∂gauss (Fin p)) atTop (𝓝 (∫ g, glance e p j v g a * glance e p j v g b ∂gauss (Fin p)))
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ((mg n a).mul (mg n b)).aestronglyMeasurable) (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
  · have c (a : Fin r) : ‖glance e p j (vn n) x a‖ ≤ 1 := (PiLp.norm_apply_le _ a).trans (glance_norm h j _ x)
    rw [norm_mul]; exact mul_le_one₀ (c a) (norm_nonneg _) (c b)
  · filter_upwards [g1] with g hg
    exact (((co a).tendsto _).comp hg).mul (((co b).tendsto _).comp hg)

theorem gram_tends (hvn : ∀ k, Tendsto (fun n => vn n k) atTop (𝓝 (v k))) (K : Finset ℕ) : Tendsto (fun n => gram (vn n) K) atTop (𝓝 (gram v K)) := by
  refine tendsto_finsetSum _ fun k _ => ?_
  have c : Continuous fun x : Ev r => vecMulVec x.ofLp x.ofLp := by
    have := PiLp.continuous_ofLp 2 fun _ : Fin r => ℝ
    exact this.matrix_vecMulVec this
  exact (c.tendsto _).comp (hvn k)

/-- **Limits of feasible lists are feasible.** -/
theorem feasible_tends (h : Simplex r e) {z : ℕ → Ev r} {zn : ℕ → ℕ → Ev r} {ε : ℕ → ℝ} (f : ∀ n, Feasible e p (ε n • 1) (vn n) (zn n)) (hε : Tendsto ε atTop (𝓝 0))
    (hvn : ∀ k, Tendsto (fun n => vn n k) atTop (𝓝 (v k))) (hzn : ∀ k, Tendsto (fun n => zn n k) atTop (𝓝 (z k))) : Feasible e p 0 v z := by
  have fr : gram v (Finset.range p) = 1 := tendsto_nhds_unique (gram_tends hvn _) (by simp only [fun n => (f n).frame]; exact tendsto_const_nhds)
  refine ⟨fr, fun j hj => ?_⟩
  have l := ((outlook_tends h fr hvn hj.le).add (hε.smul_const (1 : Mt r))).sub (gram_tends hzn (Finset.range (j + 1)))
  rw [zero_smul, outlook_eq fr hj.le] at l
  rw [le_iff]
  refine posSemidef_closed.mem_of_tendsto l (Eventually.of_forall fun n => ?_)
  have := (f n).predict j hj
  rw [le_iff] at this
  rw [outlook_eq (f n).frame hj.le]; exact this

/-- Cut a list at its length. -/
def snip (p : ℕ) (v : ℕ → Ev r) (k : ℕ) : Ev r := if k < p then v k else 0

theorem snip_gram (v : ℕ → Ev r) {j : ℕ} (hj : j ≤ p) : gram (snip p v) (Finset.range j) = gram v (Finset.range j) := gram_congr fun _ hk => if_pos ((Finset.mem_range.mp hk).trans_le hj)

theorem snip_tale (v z : ℕ → Ev r) : tale p (snip p v) (snip p z) = tale p v z := Finset.sum_congr rfl fun _ hk => by rw [snip, snip, if_pos (Finset.mem_range.mp hk), if_pos (Finset.mem_range.mp hk)]

theorem snip_feasible {L : Mt r} {v z : ℕ → Ev r} (f : Feasible e p L v z) : Feasible e p L (snip p v) (snip p z) :=
  ⟨by rw [snip_gram v le_rfl]; exact f.frame, fun j hj => by rw [snip_gram v hj.le, snip_gram z hj]; exact f.predict j hj⟩

theorem trace_mono {A B : Mt r} (h : A ≤ B) : trace A ≤ trace B := by
  have := (le_iff.mp h).trace_nonneg
  rw [trace_sub] at this; linarith

theorem le_of_sq_le_sq {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem list_bound (h : Simplex r e) {ε : ℝ} (h1 : ε ≤ 1) {v z : ℕ → Ev r} (f : Feasible e p (ε • 1) v z) (k : ℕ) : ‖snip p v k‖ ≤ r + 1 ∧ ‖snip p z k‖ ≤ r + 1 := by
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  by_cases hk : k < p
  · rw [snip, snip, if_pos hk, if_pos hk]
    have a := gram_trace v (Finset.range p)
    rw [f.frame, trace_one, Fintype.card_fin] at a
    have b := trace_mono (f.predict k hk)
    rw [gram_trace, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at b
    have c : trace (forecast e (gram v (Finset.range k))) ≤ r := by
      change clue e _ ≤ _
      rw [clue_agree h]
      refine (Finset.sum_le_sum fun i _ => (agree_most (ballot_within h (axis i)) _).trans_eq (by rw [axis_norm, one_pow])).trans_eq (by simp)
    have a' := Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hk)
    have b' := Finset.single_le_sum (f := fun k => ‖z k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have e' : ε * r ≤ r := mul_le_of_le_one_left r0 h1
    rw [Nat.succ_eq_add_one] at b'
    exact ⟨le_of_sq_le_sq (by nlinarith) (by linarith), le_of_sq_le_sq (by nlinarith) (by linarith)⟩
  · rw [snip, snip, if_neg hk, if_neg hk, norm_zero]; constructor <;> linarith

/-- A list without slack is at most the limit. -/
theorem tale_le (h : Simplex r e) {v z : ℕ → Ev r} (f : Feasible e p 0 v z) : tale p v z ≤ crown e := by
  obtain ⟨P, hP⟩ := exists_profile h
  have := probe h PosSemidef.zero f hP.toGood
  rwa [trace_zero, zero_mul, zero_div, add_zero, hP.least] at this

theorem split_angle {A s : ℝ} (hA : 0 < A) : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧ 0 < -(1 - α) * s + A * α * β := by
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t * |s| ≤ A / 2 := by
    refine ⟨min (1 / 2) (A / (2 * (|s| + 1))), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg s)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg s]
  have q : 0 < 1 + t ^ 2 := by positivity
  have t3 : t ^ 2 ≤ 1 / 4 := by nlinarith
  refine ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2), div_pos (by linarith) q, by positivity, by field_simp; ring, ?_⟩
  have e : -(1 - (1 - t ^ 2) / (1 + t ^ 2)) * s + A * ((1 - t ^ 2) / (1 + t ^ 2)) * (2 * t / (1 + t ^ 2)) = 2 * t * (A * (1 - t ^ 2) - t * s * (1 + t ^ 2)) / (1 + t ^ 2) ^ 2 := by
    field_simp; ring
  rw [e]
  have a : t * s ≤ A / 2 := (mul_le_mul_of_nonneg_left (le_abs_self s) t0.le).trans t2
  have b : 0 < A * (1 - t ^ 2) - t * s * (1 + t ^ 2) := by
    have := mul_le_mul_of_nonneg_right a q.le
    nlinarith
  positivity

/-- **Every list without slack can be improved by one more step.** -/
theorem list_split (h : Simplex r e) {v z : ℕ → Ev r} (f : Feasible e p 0 v z) : ∃ (p' : ℕ) (v' z' : ℕ → Ev r), Feasible e p' 0 v' z' ∧ tale p v z < tale p' v' z' := by
  have r0 : (0:ℝ) < r := by exact_mod_cast h.pos
  obtain ⟨m, hm, vm, last⟩ : ∃ m < p, v m ≠ 0 ∧ ∀ k, m < k → k < p → v k = 0 := by
    let S := (Finset.range p).filter fun k => v k ≠ 0
    have ne : S.Nonempty := by
      by_contra c
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at c
      have a := gram_trace v (Finset.range p)
      rw [f.frame, trace_one, Fintype.card_fin, Finset.sum_eq_zero fun k hk => by have := c hk; push Not at this; simp [this]] at a
      linarith
    have a := S.max'_mem ne
    rw [Finset.mem_filter, Finset.mem_range] at a
    refine ⟨S.max' ne, a.1, a.2, fun k hk kp => by_contra fun c => ?_⟩
    exact absurd (S.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr kp, c⟩)) (not_le.mpr hk)
  have n0 : 0 < ‖v m‖ ^ 2 := by have := norm_pos_iff.mpr vm; positivity
  have m0 := (pop_best h).1
  set c := mean (top e) / r with hc
  have c0 : 0 < c := div_pos m0 r0
  obtain ⟨α, β, α0, β0, ab, gain⟩ := split_angle (s := ⟪v m, z m⟫) (mul_pos c0 n0)
  let v' : ℕ → Ev r := fun k => if k < m then v k else if k = m then α • v m else β • v m
  let z' : ℕ → Ev r := fun k => if k ≤ m then z k else (c * α) • v m
  have vl (k) (hk : k < m) : v' k = v k := if_pos hk
  have vm' : v' m = α • v m := by simp [v']
  have vn' : v' (m + 1) = β • v m := by simp [v']
  have zl (k) (hk : k ≤ m) : z' k = z k := if_pos hk
  have zn' : z' (m + 1) = (c * α) • v m := by simp [z']
  set V := vecMulVec (v m).ofLp (v m).ofLp with hV
  have V0 : 0 ≤ V := nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star _)
  have sq' (t : ℝ) : vecMulVec (t • v m).ofLp (t • v m).ofLp = t ^ 2 • V := by
    rw [hV, ofLp_smul, smul_vecMulVec, vecMulVec_smul, smul_smul, sq]
  have gs (w : ℕ → Ev r) (j) : gram w (Finset.range (j + 1)) = gram w (Finset.range j) + vecMulVec (w j).ofLp (w j).ofLp := Finset.sum_range_succ _ _
  have g0 : gram v' (Finset.range m) = gram v (Finset.range m) := gram_congr fun k hk => vl k (Finset.mem_range.mp hk)
  have g1 : gram v' (Finset.range (m + 1)) = gram v (Finset.range m) + α ^ 2 • V := by rw [gs, g0, vm', sq']
  have full : gram v (Finset.range m) + V = 1 := by
    rw [← f.frame, hV, ← gs]
    refine Finset.sum_subset (Finset.range_subset_range.mpr hm) fun k hk hk' => ?_
    rw [last k (by simpa using hk') (Finset.mem_range.mp hk)]; simp
  have G0 : 0 ≤ gram v (Finset.range m) := nonneg_iff_posSemidef.mpr (gram_pos _ _)
  refine ⟨m + 2, v', z', ⟨?_, fun j hj => ?_⟩, ?_⟩
  · rw [gs, g1, vn', sq', add_assoc, ← add_smul, ab, one_smul, full]
  · rw [add_zero]
    rcases Nat.lt_or_ge m j with k | k
    · obtain rfl : j = m + 1 := by omega
      have a := f.predict m hm
      rw [add_zero] at a
      rw [gs, zn', sq', g1, gram_congr (w := z) fun k hk => zl k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have b := forecast_rise h G0 (T := gram v (Finset.range m) + α ^ 2 • V) (le_add_of_nonneg_right (smul_nonneg (sq_nonneg _) V0)) (by
        rw [← full]
        refine add_le_add le_rfl ?_
        have : V - α ^ 2 • V = β ^ 2 • V := by rw [sub_eq_iff_eq_add, ← add_smul, add_comm, ab, one_smul]
        rw [← sub_nonneg, this]; exact smul_nonneg (sq_nonneg _) V0)
      rw [add_sub_cancel_left, smul_smul, ← mul_pow] at b
      exact (add_le_add a le_rfl).trans b
    · have a := f.predict j (k.trans_lt hm)
      rw [add_zero] at a
      rwa [gram_congr (w := z) fun i hi => zl i (by have := Finset.mem_range.mp hi; omega), gram_congr (v := v') (w := v) fun i hi => vl i ((Finset.mem_range.mp hi).trans_le k)]
  · have t0 : tale p v z = tale m v z + ⟪v m, z m⟫ := by
      rw [tale, tale, ← Finset.sum_range_succ (fun j => ⟪v j, z j⟫)]
      exact (Finset.sum_subset (Finset.range_subset_range.mpr hm) fun k hk hk' => by rw [last k (by simpa using hk') (Finset.mem_range.mp hk), inner_zero_left]).symm
    have t1 : tale (m + 2) v' z' = tale m v z + α * ⟪v m, z m⟫ + β * (c * α * ‖v m‖ ^ 2) := by
      rw [tale, Finset.sum_range_succ, Finset.sum_range_succ, vm', vn', zl m le_rfl, zn', real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      congr 2
      exact Finset.sum_congr rfl fun k hk => by rw [vl k (Finset.mem_range.mp hk), zl k (Finset.mem_range.mp hk).le]
    rw [t0, t1]
    nlinarith

theorem tale_lt (h : Simplex r e) {v z : ℕ → Ev r} (f : Feasible e p 0 v z) : tale p v z < crown e := by
  obtain ⟨p', v', z', f', l⟩ := list_split h f
  exact l.trans_le (tale_le h f')

/-- **The gap for a fixed length**, with a small slack. -/
theorem few_below (h : Simplex r e) (p : ℕ) : ∃ ε₀ > (0:ℝ), ∃ η > (0:ℝ), ∀ v z : ℕ → Ev r, Feasible e p (ε₀ • 1) v z → tale p v z ≤ crown e - η := by
  by_contra c
  push Not at c
  have c' (n : ℕ) := c (1 / ((n:ℝ) + 1)) (by positivity) (1 / ((n:ℝ) + 1)) (by positivity)
  choose v z f t using c'
  let x : ℕ → ℕ → Ev r × Ev r := fun n k => (snip p (v n) k, snip p (z n) k)
  have K : IsCompact (univ.pi fun _ : ℕ => Metric.closedBall (0 : Ev r) (r + 1) ×ˢ Metric.closedBall (0 : Ev r) (r + 1)) := isCompact_univ_pi fun _ => (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have xK (n) : x n ∈ univ.pi fun _ : ℕ => Metric.closedBall (0 : Ev r) (r + 1) ×ˢ Metric.closedBall (0 : Ev r) (r + 1) := fun k _ => by
    have := list_bound h (by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (f n) k
    exact ⟨mem_closedBall_zero_iff.mpr this.1, mem_closedBall_zero_iff.mpr this.2⟩
  obtain ⟨y, -, φ, hφ, lim⟩ := K.tendsto_subseq xK
  have l1 (k) : Tendsto (fun n => snip p (v (φ n)) k) atTop (𝓝 (y k).1) := (continuous_fst.tendsto _).comp ((tendsto_pi_nhds.mp lim) k)
  have l2 (k) : Tendsto (fun n => snip p (z (φ n)) k) atTop (𝓝 (y k).2) := (continuous_snd.tendsto _).comp ((tendsto_pi_nhds.mp lim) k)
  have ε0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have F := feasible_tends h (fun n => snip_feasible (f (φ n))) ε0 l1 l2
  have T : Tendsto (fun n => tale p (snip p (v (φ n))) (snip p (z (φ n)))) atTop (𝓝 (tale p (fun k => (y k).1) fun k => (y k).2)) := tendsto_finsetSum _ fun k _ => (l1 k).inner (l2 k)
  have T' : Tendsto (fun n => crown e - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (crown e)) := by simpa using ε0.const_sub (crown e)
  exact absurd (le_of_tendsto_of_tendsto' T' T fun n => by rw [snip_tale]; exact (t (φ n)).le) (not_le.mpr (tale_lt h F))

theorem few_upto (h : Simplex r e) (N : ℕ) : ∃ ε₀ > (0:ℝ), ∃ η > (0:ℝ), ∀ p ≤ N, ∀ v z : ℕ → Ev r, Feasible e p (ε₀ • 1) v z → tale p v z ≤ crown e - η := by
  induction N with
  | zero =>
    obtain ⟨ε, hε, η, hη, k⟩ := few_below h 0
    exact ⟨ε, hε, η, hη, fun p hp => by rw [Nat.le_zero.mp hp]; exact k⟩
  | succ N ih =>
    obtain ⟨ε, hε, η, hη, k⟩ := few_below h (N + 1)
    obtain ⟨ε', hε', η', hη', k'⟩ := ih
    have mono {p : ℕ} {a b : ℝ} (ab : a ≤ b) {v z : ℕ → Ev r} (f : Feasible e p (a • 1) v z) : Feasible e p (b • 1) v z :=
      ⟨f.frame, fun j hj => (f.predict j hj).trans (add_le_add le_rfl (by
        rw [← sub_nonneg, ← sub_smul]; exact smul_nonneg (sub_nonneg.mpr ab) (nonneg_iff_posSemidef.mpr PosSemidef.one)))⟩
    refine ⟨min ε ε', lt_min hε hε', min η η', lt_min hη hη', fun p hp v z f => ?_⟩
    rcases Nat.lt_or_ge N p with q | q
    · obtain rfl : p = N + 1 := by omega
      linarith [k v z (mono (min_le_left _ _) f), min_le_left η η']
    · linarith [k' p q v z (mono (min_le_right _ _) f), min_le_right η η']

/-- **A bounded number of products is not enough**, for every number of centers: for every bound `m` there is `η > 0` such that no family of procedures
with at most `m` products reaches the limit of the best score up to `η` with a probability bounded away from zero. -/
theorem few_products (h : Simplex r e) (m : ℕ) : ∃ η > (0:ℝ), ∀ {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)] (ρ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (ρ k)] {n d T : ℕ → ℕ}
    (P : ∀ k, Procedure (Ω k) (n k) (d k) (Fin (r + 1) → Ev (d k))), Tendsto d atTop atTop → Tendsto (fun k => (n k : ℝ) / d k) atTop atTop → (∀ᶠ k in atTop, T k ≤ m) →
    Tendsto (fun k => (ρ k).prod (datalaw (n k) (d k)) {p | crown e - η ≤ sitescore e p.2 ((P k).result (T k) p.1 p.2)}) atTop (𝓝 0) := by
  obtain ⟨ε₀, he, η, hη, below⟩ := few_upto h (m + r)
  obtain ⟨δ, hδ, run⟩ := gap_run h he hη (S := fun p => p ≤ m + r) below
  refine ⟨η / 4, by positivity, fun {Ω} _ ρ _ {n d T} P hd hn hT => run ρ P hd hn ?_ (hT.mono fun k hk => Nat.add_le_add_right hk r)⟩
  filter_upwards [hT, (((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).const_mul_atTop hδ).eventually_ge_atTop (m:ℝ)] with k hk hk'
  exact (by exact_mod_cast hk : (T k : ℝ) ≤ m).trans hk'
end GaussianCenters
#print axioms GaussianCenters.few_products
#print axioms GaussianCenters.list_split
#print axioms GaussianCenters.few_below
