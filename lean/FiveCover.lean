import Mathlib
/-! **Chaining on a finite dimensional set.** The nets and the union bound are taken from the modules
`JointPacking`, `JointNet`, `JointNetPairs`, `JointNetScales`, `JointNetLimit` and `JointNetUnion` of
the repository gaussian-k-means-rigidity. The last part bounds the mean of the modulus. -/
open MeasureTheory Metric Real Finset Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
namespace Cover

section pack
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {r : ℝ} {A : Set E} {S : Finset E}

theorem ball_volume (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) (hr : 0 < r) :
    μ.real (ball x r) = r ^ Module.finrank ℝ E * μ.real (ball 0 1) := by
  rw [Measure.real,Measure.addHaar_ball_of_pos μ x hr,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

def Sep (S : Finset E) (r : ℝ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ dist x y

theorem packing (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (hu : r ≤ 1)
    (hs : Sep S r) (hn : ∀ x ∈ S, ‖x‖ ≤ 1) :
    (S.card : ℝ) ≤ (3/r)^Module.finrank ℝ E := by
  have h₁ : 0 < r/2 := by positivity
  have hd : (S : Set E).PairwiseDisjoint (fun x => ball x (r/2)) := by
    intro x hx y hy hxy
    exact ball_disjoint_ball (by linarith only [hs x hx y hy hxy])
  have hc : (⋃ x ∈ S, ball x (r/2)) ⊆ ball 0 (3/2) := by
    intro y hy
    obtain ⟨x,hx,he⟩ := Set.mem_iUnion₂.mp hy
    rw [mem_ball] at he ⊢
    refine (dist_triangle _ x _).trans_lt ?_
    rw [dist_zero_right]
    linarith only [he,hn x hx,hu]
  have ht : μ.real (⋃ x ∈ S, ball x (r/2)) ≤ μ.real (ball 0 (3/2)) :=
    measureReal_mono hc measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)
    (fun _ _ => measure_ball_lt_top.ne),ball_volume μ _ (by norm_num : (0:ℝ) < 3/2)] at ht
  simp_rw [ball_volume μ _ h₁] at ht
  rw [sum_const,nsmul_eq_mul,←mul_assoc] at ht
  have hv : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [show 3/r = (3/2)/(r/2) by field_simp,div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right ht hv
end pack

section net
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {r : ℝ} {A : Set E} {S : Finset E}

structure Net (A : Set E) (r : ℝ) (d : ℕ) (S : Finset E) : Prop where
  inside : ∀ x ∈ S, x ∈ A
  size : (S.card : ℝ) ≤ (3/r)^d
  covers : ∀ x ∈ A, ∃ y ∈ S, dist x y ≤ r

theorem net_exists (μ : Measure E) [μ.IsAddHaarMeasure] (hr : 0 < r) (hu : r ≤ 1)
    (ha : ∀ x ∈ A, ‖x‖ ≤ 1) :
    ∃ S : Finset E, Net A r (Module.finrank ℝ E) S := by
  classical
  let B : Set ℕ := {k | ∃ S : Finset E, S.card = k ∧ Sep S r ∧ ∀ x ∈ S, x ∈ A}
  have he : B.Nonempty := ⟨0,∅,by simp [Sep]⟩
  have hb : BddAbove B := by
    refine ⟨⌈(3/r)^Module.finrank ℝ E⌉₊,?_⟩
    rintro k ⟨S,rfl,hs,ht⟩
    have hv := packing μ hr hu hs (fun x hx => ha x (ht x hx))
    exact_mod_cast hv.trans (Nat.le_ceil _)
  obtain ⟨S,hS,hs,ht⟩ := Nat.sSup_mem he hb
  refine ⟨S,ht,packing μ hr hu hs (fun x hx => ha x (ht x hx)),?_⟩
  intro x hx
  by_contra! hh
  have hne : x ∉ S := fun h => hr.not_ge (by simpa using (hh x h).le)
  have hs' : Sep (insert x S) r := by
    intro y hy z hz hne'
    rcases mem_insert.mp hy with rfl|hy₁ <;> rcases mem_insert.mp hz with rfl|hz₁
    · exact (hne' rfl).elim
    · exact (hh _ hz₁).le
    · rw [dist_comm];exact (hh _ hy₁).le
    exact hs y hy₁ z hz₁ hne'
  have hin : S.card+1 ∈ B := by
    refine ⟨insert x S,card_insert_of_notMem hne,hs',?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    exact ht y hy
  have hlt := le_csSup hb hin
  omega
end net

section pairs
variable {E Ω : Type} [MetricSpace E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

def Tails (X : Ω → E → ℝ) (A : Set E) (μ : Measure Ω) (d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ r B : ℝ, dist x y ≤ r → 0 < r → 0 ≤ B →
    μ.real {ω | r*B ≤ |X ω x-X ω y|} ≤ 2*exp (-B^2*d/2)

def Good (F : E → ℝ) (S T : Finset E) (r B : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, dist x y ≤ r → |F x-F y| ≤ r*B

theorem pair_bound (h : Tails X A μ d) {S T : Finset E}
    (hs : ∀ x ∈ S, x ∈ A) (ht : ∀ x ∈ T, x ∈ A) (hr : 0 < r) (hl : 0 ≤ L) :
    μ.real {ω | ¬ Good (X ω) S T r L} ≤
      (S.card:ℝ) * (T.card * (2*exp (-L^2*d/2))) := by
  let bad := fun x y => {ω | dist x y ≤ r ∧ r*L < |X ω x-X ω y|}
  have he (x : E) (hx : x ∈ S) (y : E) (hy : y ∈ T) :
      μ.real (bad x y) ≤ 2*exp (-L^2*d/2) := by
    by_cases hxy : dist x y ≤ r
    · exact (measureReal_mono (fun _ hw => hw.2.le)).trans (h x (hs x hx) y (ht y hy) r L hxy hr hl)
    simp only [bad,hxy,false_and,Set.ofPred_false,measureReal_empty]
    positivity
  have hin : {ω | ¬ Good (X ω) S T r L} ⊆ ⋃ x ∈ S, ⋃ y ∈ T, bad x y := by
    intro ω hw
    simp only [Set.mem_ofPred_eq,Good] at hw
    push Not at hw
    obtain ⟨x,hx,y,hy,hxy,hb⟩ := hw
    exact Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr ⟨y,hy,hxy,hb⟩⟩
  refine (measureReal_mono hin (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  rw [←nsmul_eq_mul,←sum_const]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum (he x hx))
end pairs

section scales
variable {E Ω : Type} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

def rad (r : ℝ) (i : ℕ) := r * (1/2:ℝ)^i
def scale (L : ℝ) (i : ℕ) := 4*(L+i)
def cost (r L : ℝ) (i : ℕ) := 24 * rad r i * (L+i+1)

theorem rad_pos (hr : 0 < r) (i : ℕ) : 0 < rad r i := by unfold rad;positivity
theorem rad_zero (r : ℝ) : rad r 0 = r := by simp [rad]
theorem rad_step (r : ℝ) (i : ℕ) : rad r (i+1) = rad r i / 2 := by
  rw [rad,rad,pow_succ];ring
theorem rad_le (hr : 0 < r) (i : ℕ) : rad r i ≤ r :=
  mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem rad_lim (r : ℝ) : Tendsto (rad r) atTop (𝓝 0) := by
  unfold rad
  simpa only [mul_zero] using (tendsto_const_nhds (x := r)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

theorem cost_step (r L : ℝ) (i : ℕ) :
    cost r L i - cost r L (i+1) = 3*rad r i*scale L i := by
  rw [cost,cost,scale,rad_step,Nat.cast_succ]
  ring

theorem size_at (hl : 3/r ≤ exp (L^2)) (i : ℕ) :
    3 / rad r i ≤ exp (L^2+i) := by
  induction i with
  | zero => rwa [rad_zero,Nat.cast_zero,add_zero]
  | succ i ih =>
    rw [rad_step,div_div_eq_mul_div,Nat.cast_succ,←add_assoc,exp_add]
    have ht : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    have he := mul_le_mul ih ht (by norm_num) (exp_pos _).le
    rwa [div_mul_eq_mul_div] at he

theorem card_at (hr : 0 < r) (hl : 3/r ≤ exp (L^2))
    {S : Finset E} (a : Net A (rad r i) d S) :
    (S.card:ℝ) ≤ exp ((d:ℝ)*(L^2+i)) := by
  rw [exp_nat_mul]
  exact a.size.trans (pow_le_pow_left₀ (div_nonneg (by norm_num) (rad_pos hr i).le)
    (size_at hl i) d)

theorem expense (hd : 0 < d) (hL : 1 ≤ L) (i : ℕ) :
    (d:ℝ)*(L^2+i) + d*(L^2+(i+1)) + -(scale L i)^2*d/2 ≤ -L^2*d - i := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj : 1+3*(i:ℝ) ≤ 5*L^2+16*L*i+8*(i:ℝ)^2 := by
    have hi := Nat.cast_nonneg (α := ℝ) i
    nlinarith
  unfold scale
  linarith only [mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg i)]
end scales

section limit
variable {E Ω : Type} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

variable {S : ℕ → Finset E} {F : E → ℝ}

def Checks (S : ℕ → Finset E) (F : E → ℝ) (r L : ℝ) : Prop :=
  Good F (S 0) (S 0) (3*rad r 0) (scale L 0) ∧
  ∀ i, Good F (S i) (S (i+1)) (3*rad r i) (scale L i)

theorem tracking (hr : 0 < r) (hl : 1 ≤ L) (a : Checks S F r L)
    (hc : Continuous F) (hs : ∀ i, Net A (rad r i) d (S i)) {x : E} (hx : x ∈ A) :
    ∃ y ∈ S 0, dist x y ≤ r ∧ |F x - F y| ≤ cost r L 0 := by
  choose u hu hd using fun i => (hs i).covers x hx
  have hh (i : ℕ) : |F (u i) - F (u 0)| + cost r L i ≤ cost r L 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he : dist (u i) (u (i+1)) ≤ 3*rad r i := by
        have hm := hd (i+1)
        rw [rad_step] at hm
        have hm' := hd i
        rw [dist_comm] at hm'
        linarith only [hm,hm',dist_triangle (u i) x (u (i+1)),rad_pos hr i]
      have hv := a.2 i (u i) (hu i) (u (i+1)) (hu (i+1)) he
      rw [abs_sub_comm] at hv
      linarith only [ih,hv,cost_step r L i,abs_sub_le (F (u (i+1))) (F (u i)) (F (u 0))]
  have hlim : Tendsto u atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun i => dist_nonneg)
      (fun i => (dist_comm _ _).le.trans (hd i)) (rad_lim r)
  refine ⟨u 0,hu 0,(hd 0).trans_eq (rad_zero _),?_⟩
  apply le_of_tendsto (((hc.tendsto x).comp hlim).sub_const (F (u 0))).abs
  filter_upwards with i
  have hp := rad_pos hr i
  have hl' : 0 < L := by linarith
  have hm : 0 ≤ cost r L i := by unfold cost;positivity
  exact (le_add_of_nonneg_right hm).trans (hh i)

theorem modulus (hr : 0 < r) (hl : 1 ≤ L) (a : Checks S F r L)
    (hc : Continuous F) (hs : ∀ i, Net A (rad r i) d (S i)) :
    ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r → |F x-F y| ≤ 108*r*L := by
  intro x hx y hy hd
  obtain ⟨p,hp,hpx,h₁⟩ := tracking hr hl a hc hs hx
  obtain ⟨q,hq,hqy,h₂⟩ := tracking hr hl a hc hs hy
  have h₃ := a.1 p hp q hq (by
    rw [rad_zero]
    rw [dist_comm] at hpx
    linarith only [dist_triangle p x q,dist_triangle x y q,hpx,hqy,hd])
  rw [abs_sub_comm] at h₂
  simp only [cost,scale,rad_zero,Nat.cast_zero,add_zero] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hl hr.le,
    abs_sub_le (F x) (F p) (F y),abs_sub_le (F p) (F q) (F y)]
end limit

section union
variable {E Ω : Type} [NormedAddCommGroup E] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set E}
    {X : Ω → E → ℝ} {d i : ℕ} {r L : ℝ}

theorem union_bound (B : ℕ → Set Ω) (u : ℝ) (hu : 0 ≤ u)
    (h : ∀ i, μ.real (B i) ≤ u * (1/2:ℝ)^i) : μ.real (⋃ i, B i) ≤ 2*u := by
  have hs : HasSum (fun i : ℕ => u*(1/2:ℝ)^i) (2*u) := by
    rw [show 2*u = u * (1-1/2:ℝ)⁻¹ by ring]
    exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left u
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun i : ℕ =>
    show 0 ≤ u*(1/2:ℝ)^i by positivity) hs.summable
  rw [hs.tsum_eq] at ht
  rw [ht]
  refine (measure_iUnion_le B).trans (ENNReal.tsum_le_tsum fun i => ?_)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).mpr (h i)

variable {S : ℕ → Finset E} {j : ℕ}

theorem one_level (hd : 0 < d) (h : Tails X A μ d) (hr : 0 < r) (hL : 1 ≤ L)
    (hl : 3/r ≤ exp (L^2)) (hs : ∀ i, Net A (rad r i) d (S i)) (hj : j ≤ i+1) :
    μ.real {ω | ¬Good (X ω) (S i) (S j) (3*rad r i) (scale L i)} ≤
      2*exp (-L^2*d)*(1/2:ℝ)^i := by
  have h₁ := card_at hr hl (hs i)
  have h₂ := card_at hr hl (hs j)
  have hj' : (j:ℝ) ≤ i+1 := by exact_mod_cast hj
  have h₃ := h₂.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add_right hj' (L^2)) (Nat.cast_nonneg d)))
  have hv := pair_bound h (hs i).inside (hs j).inside
    (show 0 < 3*rad r i from mul_pos (by norm_num) (rad_pos hr i))
    (show 0 ≤ scale L i by unfold scale; linarith only [hL,Nat.cast_nonneg (α := ℝ) i])
  refine hv.trans ((mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₃ (by positivity))
    (by positivity) (exp_pos _).le).trans ?_)
  have he : exp (-(i:ℝ)) ≤ (1/2:ℝ)^i := by
    rw [show -(i:ℝ) = i*(-1:ℝ) by ring,exp_nat_mul]
    apply pow_le_pow_left₀ (exp_pos _).le
    rw [exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have ha := exp_le_exp.mpr (expense hd hL i)
  rw [exp_add,exp_add,sub_eq_add_neg,exp_add] at ha
  linarith only [ha,mul_le_mul_of_nonneg_left he (exp_pos (-L^2*d)).le]

theorem failure (hd : 0 < d) (h : Tails X A μ d) (hr : 0 < r) (hL : 1 ≤ L)
    (hl : 3/r ≤ exp (L^2)) (hs : ∀ i, Net A (rad r i) d (S i)) :
    μ.real {ω | ¬Checks S (X ω) r L} ≤ 6*exp (-L^2*d) := by
  let B := fun i => {ω | ¬Good (X ω) (S i) (S (i+1)) (3*rad r i) (scale L i)}
  let C := {ω | ¬Good (X ω) (S 0) (S 0) (3*rad r 0) (scale L 0)}
  have ht : {ω | ¬Checks S (X ω) r L} ⊆ C ∪ ⋃ i, B i := by
    intro ω hω
    by_cases hc : ω ∈ C
    · exact Or.inl hc
    apply Or.inr
    by_contra hg
    exact hω ⟨not_not.mp hc,fun i => not_not.mp (fun hi => hg (Set.mem_iUnion.mpr ⟨i,hi⟩))⟩
  have hc : μ.real C ≤ 2*exp (-L^2*d) := by
    simpa only [pow_zero,mul_one] using one_level hd h hr hL hl hs (i := 0) (j := 0) (by decide)
  have hb := union_bound (μ := μ) B (2*exp (-L^2*d)) (by positivity)
    (fun i => one_level hd h hr hL hl hs (i := i) le_rfl)
  refine (measureReal_mono ht (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  linarith only [hc,hb]
end union

end Cover
end GaussianCenters
#print axioms GaussianCenters.Cover.failure
