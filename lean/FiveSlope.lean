import FiveAmplitude
/-! **All nearly optimal paths have nearly the same gain** in every direction that is present in the
potential with a positive size. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (onScores infimum rowterm logpart)
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-- Bounded, Lipschitz and centered functions of the scores. -/
structure Fine (f : Ev r → ℝ) : Prop where
  tame : ∃ L B, Tame L B f
  cen : ∫ g, f g ∂gau (1 : Mt r) = 0

theorem Fine.zero : Fine (r := r) fun _ => 0 := ⟨⟨0, 0, ⟨fun _ _ => by simp, fun _ => by simp⟩⟩, by simp⟩

theorem Fine.smul {f : Ev r → ℝ} (h : Fine f) (a : ℝ) : Fine fun x => a * f x := by
  obtain ⟨L, B, t⟩ := h.tame
  exact ⟨⟨_, _, tame_scale' t a⟩, by rw [integral_const_mul, h.cen, mul_zero]⟩

theorem agree_zero (R : Mt r) : agree (fun _ => 0) R = 0 := by simp [agree]

theorem agree_nonneg (f : Ev r → ℝ) (R : Mt r) : 0 ≤ agree f R := integral_nonneg fun _ => sq_nonneg _

section two
variable {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F G : Y → (Fin r → ℝ) → ℝ}

theorem uniform_tame (h : ∀ y, Fine (onScores F y)) : ∃ L B, ∀ y, Tame L B (onScores F y) := by
  choose L B t using fun y => (h y).tame
  refine ⟨∑ y, |L y|, ∑ y, |B y|, fun y => ⟨fun x z => ((t y).lip x z).trans ?_, fun x => ((t y).bdd x).trans ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right ((le_abs_self (L y)).trans (Finset.single_le_sum (f := fun y => |L y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y))) (norm_nonneg (x - z))
    linarith
  · exact (le_abs_self (B y)).trans (Finset.single_le_sum (f := fun y => |B y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y))

theorem total_split (h : ∀ y, F y = (fun _ => 0) ∨ G y = fun _ => 0) (s : ℝ) (R : Mt r) :
    total (fun y x => F y x + s * G y x) ν R = total F ν R + s ^ 2 * total G ν R := by
  rw [total_sum, total_sum, total_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases h y with q | q
  · have e1 : onScores (fun y x => F y x + s * G y x) y = fun v => s * onScores G y v := by funext v; simp [onScores, q]
    have e2 : onScores F y = fun _ => 0 := by funext v; simp [onScores, q]
    rw [e1, e2, agree_smul, agree_zero]; ring
  · have e1 : onScores (fun y x => F y x + s * G y x) y = onScores F y := by funext v; simp [onScores, q]
    have e2 : onScores G y = fun _ => 0 := by funext v; simp [onScores, q]
    rw [e1, e2, agree_zero]; ring

/-- **The limit functional is nearly linear in the square of the size.** -/
theorem cold_mid [Nonempty (Fin r)] (hF : ∀ y, Fine (onScores F y)) (hG : ∀ y, Fine (onScores G y)) (h : ∀ y, F y = (fun _ => 0) ∨ G y = fun _ => 0) {K : ℝ} (hK : Cap (total G ν) K)
    {x δ : ℝ} (hx : 0 < x) (h0 : 0 ≤ δ) (hδ : δ ≤ x) :
    2 * cold (fun R => total F ν R + x * total G ν R) - K * δ ^ 2 / x ≤
      cold (fun R => total F ν R + (x + δ) * total G ν R) + cold (fun R => total F ν R + (x - δ) * total G ν R) := by
  obtain ⟨L, B, tF⟩ := uniform_tame hF
  obtain ⟨L', B', tG⟩ := uniform_tame hG
  have cF (y : Y) := (hF y).cen
  have cG (y : Y) := (hG y).cen
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 le_rfl zero_le_one)
  have tS (s : ℝ) (y : Y) : Tame (L + |s| * L') (B + |s| * B') (onScores (fun y x => F y x + s * G y x) y) := tame_add (tF y) (tame_scale' (tG y) s)
  have cS (s : ℝ) (y : Y) : ∫ g, onScores (fun y x => F y x + s * G y x) y g ∂gau (1 : Mt r) = 0 := by
    change ∫ g, (onScores F y g + s * onScores G y g) ∂gau (1 : Mt r) = 0
    rw [integral_add (bdd_int (tF y).continuous.measurable (tF y).bdd) ((bdd_int (tG y).continuous.measurable (tG y).bdd).const_mul s), integral_const_mul, cF, cG]; ring
  set u := √(x + δ) with hu
  set v := √(x - δ) with hv
  have u2 : u ^ 2 = x + δ := Real.sq_sqrt (by linarith)
  have v2 : v ^ 2 = x - δ := Real.sq_sqrt (by linarith)
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have c := cold_convex (ν := ν) (tS u) (tS v) (cS u) (cS v) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e : (fun y x => 1 / 2 * (F y x + u * G y x) + 1 / 2 * (F y x + v * G y x)) = fun y x => F y x + (u + v) / 2 * G y x := by funext y x; ring
  have t (s : ℝ) : total (fun y x => F y x + s * G y x) ν = fun R => total F ν R + s ^ 2 * total G ν R := funext fun R => total_split h s R
  rw [e, t, t, t, u2, v2] at c
  -- the middle size
  have m1 : ((u + v) / 2) ^ 2 ≤ x := by nlinarith [sq_nonneg (u - v)]
  have m2 : x - ((u + v) / 2) ^ 2 ≤ δ ^ 2 / (2 * x) := by
    rw [le_div_iff₀ (by positivity)]
    have p : (u * v) ^ 2 = x ^ 2 - δ ^ 2 := by rw [mul_pow, u2, v2]; ring
    have q : u * v ≤ x := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg δ]) hx.le |>.2
    have w : ((u + v) / 2) ^ 2 = (x + u * v) / 2 := by linear_combination (1 / 4) * u2 + (1 / 4) * v2
    have uv : 0 ≤ u * v := mul_nonneg u0 v0
    rw [w]
    nlinarith
  have cap (s : ℝ) : ∃ M, Cap (fun R => total F ν R + s * total G ν R) M := by
    refine ⟨B ^ 2 + |s| * K, fun R h0 h1 => (abs_add_le _ _).trans (add_le_add (total_cap tF R h0 h1) ?_)⟩
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK R h0 h1) (abs_nonneg s)
  obtain ⟨M1, k1⟩ := cap x
  obtain ⟨M2, k2⟩ := cap (((u + v) / 2) ^ 2)
  have n := cold_near k1 k2 (ε := δ ^ 2 / (2 * x) * K) fun R h0 h1 => by
    have : total F ν R + x * total G ν R - (total F ν R + ((u + v) / 2) ^ 2 * total G ν R) = (x - ((u + v) / 2) ^ 2) * total G ν R := by ring
    simp only
    rw [this, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x - ((u + v) / 2) ^ 2)]
    exact mul_le_mul m2 (hK R h0 h1) (abs_nonneg _) (by positivity)
  have n1 := (abs_le.mp n).2
  have k : K * δ ^ 2 / x = 2 * (δ ^ 2 / (2 * x) * K) := by field_simp
  rw [k]
  linarith

/-- The gains of two nearly optimal paths. -/
theorem slope_near [Nonempty (Fin r)] (hF : ∀ y, Fine (onScores F y)) (hG : ∀ y, Fine (onScores G y)) (h : ∀ y, F y = (fun _ => 0) ∨ G y = fun _ => 0) {K : ℝ} (hK : Cap (total G ν) K)
    {x δ η : ℝ} (hx : 0 < x) (h0 : 0 ≤ δ) (hδ : δ ≤ x) {p p' : Path r}
    (hp : p.A + gain (fun R => total F ν R + x * total G ν R) p / 2 ≤ cold (fun R => total F ν R + x * total G ν R) + η)
    (hp' : p'.A + gain (fun R => total F ν R + x * total G ν R) p' / 2 ≤ cold (fun R => total F ν R + x * total G ν R) + η) :
    δ * (gain (total G ν) p' - gain (total G ν) p) ≤ 4 * η + 2 * K * δ ^ 2 / x := by
  obtain ⟨L, B, tF⟩ := uniform_tame hF
  have cap (s : ℝ) : Cap (fun R => total F ν R + s * total G ν R) (B ^ 2 + |s| * K) := fun R h0 h1 => by
    refine (abs_add_le _ _).trans (add_le_add (total_cap tF R h0 h1) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK R h0 h1) (abs_nonneg s)
  have m := cold_mid (ν := ν) hF hG h hK hx h0 hδ
  have a := cold_le (cap (x + δ)) p
  have b := cold_le (cap (x - δ)) p'
  have g (s : ℝ) (p : Path r) : gain (fun R => total F ν R + s * total G ν R) p = gain (total F ν) p + s * gain (total G ν) p := by rw [gain_add, gain_smul]
  rw [g] at a b hp hp'
  have k : 2 * K * δ ^ 2 / x = 2 * (K * δ ^ 2 / x) := by ring
  rw [k]
  linarith
end two

/-! ### A base potential with finitely many directions -/
section many
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Ev r → ℝ} {S T : ι → Ev r → ℝ}

/-- The agreement in a direction. A direction has two parts. -/
def dir (S T : ι → Ev r → ℝ) (i : ι) (R : Mt r) : ℝ := agree (S i) R + agree (T i) R

/-- The base agreement with all directions at the same weight. -/
def mixed (f : Ev r → ℝ) (S T : ι → Ev r → ℝ) (w : ℝ) (R : Mt r) : ℝ := agree f R + w * ∑ i, dir S T i R

/-- The marks: the base and two marks for each direction. -/
abbrev Marks (ι : Type) := Option (ι × Bool)

/-- **Two nearly optimal paths have nearly the same gain in each direction.** -/
theorem direction_near [Nonempty (Fin r)] (hf : Fine f) (hS : ∀ i, Fine (S i)) (hT : ∀ i, Fine (T i)) (i : ι) {K : ℝ} (hK : Cap (dir S T i) K) {w δ η : ℝ} (hw : 0 < w) (h0 : 0 ≤ δ) (hδ : δ ≤ w) {p p' : Path r}
    (hp : p.A + gain (mixed f S T w) p / 2 ≤ cold (mixed f S T w) + η) (hp' : p'.A + gain (mixed f S T w) p' / 2 ≤ cold (mixed f S T w) + η) :
    δ * (gain (dir S T i) p' - gain (dir S T i) p) ≤ 4 * η + 2 * K * δ ^ 2 / w := by
  classical
  let _ : MeasurableSpace (Marks ι) := ⊤
  have _ : MeasurableSingletonClass (Marks ι) := ⟨fun _ => trivial⟩
  let ν : Measure (Marks ι) := uniformOn univ
  have pν : IsProbabilityMeasure ν := isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  set N : ℝ := (Fintype.card (Marks ι) : ℝ) with hN
  have N0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have wt (y : Marks ι) : ν.real {y} = N⁻¹ := by
    have : ν {y} = (Fintype.card (Marks ι) : ENNReal)⁻¹ := by
      simp only [ν, uniformOn_univ, Measure.count_singleton, one_div]
    rw [measureReal_def, this, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  let U (j : ι) (b : Bool) : Ev r → ℝ := if b then S j else T j
  have hU (j b) : Fine (U j b) := by cases b; exacts [hT j, hS j]
  let F : Marks ι → (Fin r → ℝ) → ℝ
    | none => fun x => √N * f (toLp 2 x)
    | some (j, b) => if j = i then fun _ => 0 else fun x => √N * √w * U j b (toLp 2 x)
  let G : Marks ι → (Fin r → ℝ) → ℝ
    | none => fun _ => 0
    | some (j, b) => if j = i then fun x => √N * U j b (toLp 2 x) else fun _ => 0
  have hF (y : Marks ι) : Fine (onScores F y) := by
    rcases y with _ | ⟨j, b⟩
    · exact hf.smul _
    · by_cases q : j = i
      · have : onScores F (some (j, b)) = fun _ => 0 := by funext v; simp [onScores, F, q]
        rw [this]; exact Fine.zero
      · have : onScores F (some (j, b)) = fun v => √N * √w * U j b v := by funext v; simp [onScores, F, q]
        rw [this]; exact (hU j b).smul _
  have hG (y : Marks ι) : Fine (onScores G y) := by
    rcases y with _ | ⟨j, b⟩
    · exact Fine.zero
    · by_cases q : j = i
      · have : onScores G (some (j, b)) = fun v => √N * U j b v := by funext v; simp [onScores, G, q]
        rw [this]; exact (hU j b).smul _
      · have : onScores G (some (j, b)) = fun _ => 0 := by funext v; simp [onScores, G, q]
        rw [this]; exact Fine.zero
  have dis (y : Marks ι) : F y = (fun _ => 0) ∨ G y = fun _ => 0 := by
    rcases y with _ | ⟨j, b⟩
    · exact Or.inr rfl
    · by_cases q : j = i
      · left; simp [F, q]
      · right; simp [G, q]
  have sN : √N ^ 2 = N := Real.sq_sqrt N0.le
  have sw : √w ^ 2 = w := Real.sq_sqrt hw.le
  have nn : N⁻¹ * N = 1 := inv_mul_cancel₀ N0.ne'
  have dU (j : ι) (R : Mt r) : ∑ b, agree (U j b) R = dir S T j R := by rw [Fintype.sum_bool]; rfl
  have eG : total G ν = dir S T i := by
    funext R
    rw [total_sum, Fintype.sum_option, Fintype.sum_prod_type]
    have a : agree (onScores G none) R = 0 := agree_zero R
    rw [a, mul_zero, zero_add, Finset.sum_eq_single i, ← dU]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have : onScores G (some (i, b)) = fun v => √N * U i b v := by funext v; simp [onScores, G]
      rw [this, agree_smul, wt, sN, ← mul_assoc, nn, one_mul]
    · intro j _ q
      refine Finset.sum_eq_zero fun b _ => ?_
      have : onScores G (some (j, b)) = fun _ => 0 := by funext v; simp [onScores, G, q]
      rw [this, agree_zero, mul_zero]
    · intro q; exact absurd (Finset.mem_univ i) q
  have eF : (fun R => total F ν R + w * total G ν R) = mixed f S T w := by
    funext R
    rw [eG, total_sum, Fintype.sum_option, Fintype.sum_prod_type, mixed]
    have a : agree (onScores F none) R = N * agree f R := by
      have : onScores F none = fun v => √N * f v := rfl
      rw [this, agree_smul, sN]
    have b (j : ι) : ∑ b, ν.real {some (j, b)} * agree (onScores F (some (j, b))) R = if j = i then 0 else w * dir S T j R := by
      split_ifs with q
      · refine Finset.sum_eq_zero fun b _ => ?_
        have : onScores F (some (j, b)) = fun _ => 0 := by funext v; simp [onScores, F, q]
        rw [this, agree_zero, mul_zero]
      · rw [← dU, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have : onScores F (some (j, b)) = fun v => √N * √w * U j b v := by funext v; simp [onScores, F, q]
        rw [this, agree_smul, wt, mul_pow, sN, sw, ← mul_assoc, ← mul_assoc, nn, one_mul]
    rw [a, wt, ← mul_assoc, nn, one_mul, Finset.sum_congr rfl fun j _ => b j, add_assoc]
    congr 1
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun j => w * dir S T j R) (Finset.mem_univ i), if_pos rfl, zero_add, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  have := slope_near (ν := ν) hF hG dis (K := K) (by rw [eG]; exact hK) hw h0 hδ (p := p) (p' := p') (η := η) (by rw [eF]; exact hp) (by rw [eF]; exact hp')
  rwa [eG] at this
end many
end GaussianCenters
#print axioms GaussianCenters.direction_near
