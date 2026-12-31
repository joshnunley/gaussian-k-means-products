import FivePath
import PursuitEqualSteps
import PursuitPathTree
/-! **Many small rows per dimension.** The gain along a step path is the value at the identity minus the
time average along the path. When the number of rows per dimension grows and the size of a row falls
at the matching rate, the pressure formula tends to an infimum over step paths which only sees the
agreement function of the rows. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (onScores onScores_meas infimum rowterm rowterm_int infimum_bdd equal_steps EqualPath at_pos at_cap)
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ}

/-! ### Telescoping -/
section diff
variable {G : Type*} [AddCommGroup G]

/-- The increments of a finite sequence, the first one from a given value. -/
def diff {n : ℕ} (R : G) (u : Fin (n + 1) → G) : Fin (n + 1) → G := Fin.cases (u 0 - R) fun i => u i.succ - u i.castSucc

theorem diff_succ {n : ℕ} (R : G) (u : Fin (n + 2) → G) (j : Fin (n + 1)) : diff R u j.succ = diff (u 0) (fun i => u i.succ) j := by
  refine Fin.cases rfl (fun i => ?_) j
  change u i.succ.succ - u i.succ.castSucc = u i.succ.succ - u i.castSucc.succ
  rw [Fin.succ_castSucc]

theorem diff_upto {n : ℕ} (R : G) (u : Fin (n + 1) → G) (j : Fin (n + 1)) : (∑ i, if i ≤ j then diff R u i else 0) = u j - R := by
  induction n generalizing R with
  | zero =>
    rw [Fin.fin_one_eq_zero j]
    simp [diff]
  | succ n ih =>
    rw [Fin.sum_univ_succ, if_pos (Fin.zero_le j)]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Finset.sum_eq_zero fun i _ => if_neg (not_le.mpr (Fin.succ_pos i)), add_zero]; rfl
    · have := ih (u 0) (fun i => u i.succ) k
      simp only [Fin.succ_le_succ_iff, diff_succ, this]
      change u 0 - R + (u k.succ - u 0) = u k.succ - R
      abel
end diff

theorem inc_diff (p : Path r) : p.inc = diff 0 p.q := by
  funext j
  refine Fin.cases ?_ (fun i => rfl) j
  change p.q 0 = p.q 0 - 0
  rw [sub_zero]

theorem climbs_append (c : Mt r → ℝ) (x : ℝ × Mt r) : ∀ (l : List (ℝ × Mt r)) (R : Mt r),
    climbs c R (l ++ [x]) = climbs c R l + x.1 * (c (R + (l.map Prod.snd).sum + x.2) - c (R + (l.map Prod.snd).sum))
  | [], R => by simp [climbs]
  | s :: l, R => by
    rw [List.cons_append, climbs, climbs, climbs_append c x l, List.map_cons, List.sum_cons]
    simp only [add_assoc]

theorem climbs_ofFn (c : Mt r → ℝ) : ∀ {n : ℕ} (R : Mt r) (s : Fin (n + 1) → ℝ) (u : Fin (n + 1) → Mt r),
    climbs c R (List.ofFn fun j => (s j, diff R u j)) = ∑ j, s j * diff (c R) (fun i => c (u i)) j
  | 0, R, s, u => by simp [climbs, diff]
  | n + 1, R, s, u => by
    rw [List.ofFn_succ, climbs, Fin.sum_univ_succ]
    have e : R + diff R u 0 = u 0 := by change R + (u 0 - R) = _; abel
    simp only [e, diff_succ]
    rw [climbs_ofFn c (u 0) (fun j => s j.succ) fun i => u i.succ]
    rfl

theorem gain_sum (c : Mt r → ℝ) (p : Path r) : gain c p = ∑ j, p.s j * diff (c 0) (fun i => c (p.q i)) j + (c 1 - c (p.q (Fin.last p.l))) := by
  have e : ((List.ofFn fun j => (p.s j, diff 0 p.q j)).map Prod.snd).sum = p.q (Fin.last p.l) := by
    rw [List.map_ofFn, List.sum_ofFn, ← p.sum_inc, inc_diff]; rfl
  rw [gain, moves, climbs_append, inc_diff, climbs_ofFn, e, zero_add, one_mul]
  rw [add_sub_cancel]

/-- The index of the last jump up to a time. -/
theorem last_jump (p : Path r) {t : ℝ} (ht : 0 ≤ t) : ∃ j, ∀ i, p.s i ≤ t ↔ i ≤ j := by
  let I := Finset.univ.filter fun i => p.s i ≤ t
  have h0 : I.Nonempty := ⟨0, by simp [I, p.start, ht]⟩
  refine ⟨I.max' h0, fun i => ⟨fun h => I.le_max' i (by simp [I, h]), fun h => (p.increasing.monotone h).trans ?_⟩⟩
  exact (Finset.mem_filter.mp (I.max'_mem h0)).2

theorem at_value (p : Path r) {t : ℝ} {j : Fin (p.l + 1)} (h : ∀ i, p.s i ≤ t ↔ i ≤ j) : p.at' t = p.q j := by
  rw [Path.at', inc_diff]
  simp only [h]
  rw [diff_upto, sub_zero]

theorem along (c : Mt r → ℝ) (p : Path r) {t : ℝ} (ht : 0 ≤ t) : c (p.at' t) = c 0 + ∑ j, if p.s j ≤ t then diff (c 0) (fun i => c (p.q i)) j else 0 := by
  obtain ⟨j, h⟩ := last_jump p ht
  rw [at_value p h]
  simp only [h]
  rw [diff_upto]; ring

theorem after_int (s : ℝ) : IntervalIntegrable (fun t => if s ≤ t then (1:ℝ) else 0) volume 0 1 := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ (Eventually.of_forall fun v => ?_)
  · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
  · change ‖(if s ≤ v then (1:ℝ) else 0)‖ ≤ ‖(1:ℝ)‖
    split_ifs <;> simp

theorem along_eq (c : Mt r → ℝ) (p : Path r) : EqOn (fun t => c (p.at' t)) (fun t => c 0 + ∑ j, (if p.s j ≤ t then (1:ℝ) else 0) * diff (c 0) (fun i => c (p.q i)) j) (uIcc 0 1) := fun t ht => by
  rw [uIcc_of_le zero_le_one] at ht
  change c (p.at' t) = _
  rw [along c p ht.1]
  simp only [ite_mul, one_mul, zero_mul]

theorem jumps_int (c : Mt r → ℝ) (p : Path r) : IntervalIntegrable (fun t => ∑ j, (if p.s j ≤ t then (1:ℝ) else 0) * diff (c 0) (fun i => c (p.q i)) j) volume 0 1 := by
  have := IntervalIntegrable.sum (μ := volume) (a := 0) (b := 1) (f := fun j t => (if p.s j ≤ t then (1:ℝ) else 0) * diff (c 0) (fun i => c (p.q i)) j) Finset.univ fun j _ => (after_int _).mul_const _
  have e : (fun t => ∑ j, (if p.s j ≤ t then (1:ℝ) else 0) * diff (c 0) (fun i => c (p.q i)) j) = ∑ j, fun t => (if p.s j ≤ t then (1:ℝ) else 0) * diff (c 0) (fun i => c (p.q i)) j := by
    funext t; rw [Finset.sum_apply]
  rw [e]; exact this

theorem along_int (c : Mt r → ℝ) (p : Path r) : IntervalIntegrable (fun t => c (p.at' t)) volume 0 1 := by
  have i : IntervalIntegrable (fun t => c 0 + ∑ j, (if p.s j ≤ t then (1:ℝ) else 0) * diff (c 0) (fun i => c (p.q i)) j) volume 0 1 :=
    intervalIntegrable_const.add (jumps_int c p)
  exact i.congr fun t ht => (along_eq c p (uIoc_subset_uIcc ht)).symm

/-- **The gain is the value at the identity minus the time average.** -/
theorem gain_eq (c : Mt r → ℝ) (p : Path r) : gain c p = c 1 - ∫ t in (0:ℝ)..1, c (p.at' t) := by
  rw [intervalIntegral.integral_congr (along_eq c p), intervalIntegral.integral_add intervalIntegrable_const (jumps_int c p),
    intervalIntegral.integral_finsetSum fun j _ => (after_int _).mul_const _]
  simp only [intervalIntegral.integral_mul_const]
  have e (j) : ∫ t in (0:ℝ)..1, (if p.s j ≤ t then (1:ℝ) else 0) = 1 - p.s j := by
    rw [Path.part_int (p.below j).le zero_le_one, max_eq_right (by rw [← p.start]; exact p.increasing.monotone (Fin.zero_le j))]
  simp only [e]
  have f := diff_upto (c 0) (fun i => c (p.q i)) (Fin.last p.l)
  simp only [Fin.le_last, if_true] at f
  rw [gain_sum]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, f, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul]; ring

/-! ### The gain as a function of the agreement -/
theorem climbs_add (c c' : Mt r → ℝ) : ∀ (l : List (ℝ × Mt r)) (R : Mt r), climbs (fun x => c x + c' x) R l = climbs c R l + climbs c' R l
  | [], _ => by simp [climbs]
  | s :: l, R => by rw [climbs, climbs, climbs, climbs_add c c' l]; ring

theorem climbs_smul (a : ℝ) (c : Mt r → ℝ) : ∀ (l : List (ℝ × Mt r)) (R : Mt r), climbs (fun x => a * c x) R l = a * climbs c R l
  | [], _ => by simp [climbs]
  | s :: l, R => by rw [climbs, climbs, climbs_smul a c l]; ring

theorem gain_add (c c' : Mt r → ℝ) (p : Path r) : gain (fun x => c x + c' x) p = gain c p + gain c' p := climbs_add _ _ _ _
theorem gain_smul (a : ℝ) (c : Mt r → ℝ) (p : Path r) : gain (fun x => a * c x) p = a * gain c p := climbs_smul _ _ _ _
theorem gain_zero (p : Path r) : gain (fun _ => 0) p = 0 := by simpa using gain_smul 0 (fun _ => 0) p

theorem gain_finset {ι : Type*} (I : Finset ι) (c : ι → Mt r → ℝ) (p : Path r) : gain (fun x => ∑ i ∈ I, c i x) p = ∑ i ∈ I, gain (c i) p := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using gain_zero p
  | insert i I hi ih => simp only [Finset.sum_insert hi]; rw [gain_add, ih]

/-- A bound on the covariances between zero and the identity. -/
def Cap (c : Mt r → ℝ) (M : ℝ) : Prop := ∀ R : Mt r, 0 ≤ R → R ≤ 1 → |c R| ≤ M

theorem Cap.gain {c : Mt r → ℝ} {M : ℝ} (h : Cap c M) (p : Path r) : |gain c p| ≤ 2 * M := by
  rw [gain_eq]
  have a := h 1 zero_le_one le_rfl
  have b : ‖∫ t in (0:ℝ)..1, c (p.at' t)‖ ≤ M * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => h _ (at_pos p t) (at_cap p t)
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at b
  exact (abs_sub _ _).trans (by linarith)

/-- **The limit functional.** -/
def cold (c : Mt r → ℝ) : ℝ := ⨅ p : Path r, p.A + gain c p / 2

theorem cold_bdd {c : Mt r → ℝ} {M : ℝ} (h : Cap c M) : BddBelow (range fun p : Path r => p.A + gain c p / 2) :=
  ⟨-M, by rintro _ ⟨p, rfl⟩; have := (abs_le.mp (h.gain p)).1; have := p.A_nonneg; simp only; linarith⟩

theorem cold_le {c : Mt r → ℝ} {M : ℝ} (h : Cap c M) (p : Path r) : cold c ≤ p.A + gain c p / 2 := ciInf_le (cold_bdd h) p

/-- Close agreements have close limits. -/
theorem cold_near {c c' : Mt r → ℝ} {M M' ε : ℝ} (h : Cap c M) (h' : Cap c' M') (e : Cap (fun x => c x - c' x) ε) : |cold c - cold c'| ≤ ε := by
  have g (p : Path r) : |gain c p - gain c' p| ≤ 2 * ε := by
    have := e.gain p
    have q : GaussianCenters.gain c p = GaussianCenters.gain (fun x => c x - c' x) p + GaussianCenters.gain c' p := by rw [← gain_add]; congr 1; funext x; ring
    rw [q]; simp only [add_sub_cancel_right]; exact this
  have a : cold c - ε ≤ cold c' := le_ciInf fun p => by
    have := cold_le h p; have := (abs_le.mp (g p)).2; linarith
  have b : cold c' - ε ≤ cold c := le_ciInf fun p => by
    have := cold_le h' p; have := (abs_le.mp (g p)).1; linarith
  rw [abs_le]; constructor <;> linarith

theorem agree_cap {δ : ℝ} {f : Ev r → ℝ} (h : Within δ f) : Cap (agree f) (δ ^ 2) := fun R _ _ =>
  mean_le fun g => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (mean_le fun g' => h.le _) 2

theorem agree_smul (a : ℝ) (f : Ev r → ℝ) (R : Mt r) : agree (fun x => a * f x) R = a ^ 2 * agree f R := by
  simp only [agree, integral_const_mul, mul_pow]

/-! ### Many small rows -/
section limit
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ}

/-- The agreement of the marked rows, averaged over the mark. -/
def total (F : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) (R : Mt r) : ℝ := ∫ y, agree (onScores F y) R ∂ν

theorem agree_marked (mF : Measurable (Function.uncurry F)) (R : Mt r) : Measurable fun y => agree (onScores F y) R := by
  have m := onScores_meas mF
  have m3 : Measurable fun q : (Y × Ev r) × Ev r => onScores F q.1.1 (q.1.2 + q.2) := m.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  have m2 : Measurable fun q : Y × Ev r => (∫ g, onScores F q.1 (q.2 + g) ∂gau (1 - R)) ^ 2 := (m3.stronglyMeasurable.integral_prod_right (ν := gau (1 - R))).measurable.pow_const 2
  exact (m2.stronglyMeasurable.integral_prod_right (ν := gau R)).measurable

theorem agree_mean_int (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Tame L B (onScores F y)) {R : Mt r} (h0 : 0 ≤ R) (h1 : R ≤ 1) : Integrable (fun y => agree (onScores F y) R) ν :=
  Integrable.of_bound (agree_marked mF R).aestronglyMeasurable (B ^ 2) (Eventually.of_forall fun y => agree_cap ⟨(hF y).continuous.measurable, (hF y).bdd⟩ R h0 h1)

theorem total_cap (hF : ∀ y, Tame L B (onScores F y)) : Cap (total F ν) (B ^ 2) := fun R h0 h1 =>
  mean_le fun y => agree_cap ⟨(hF y).continuous.measurable, (hF y).bdd⟩ R h0 h1

/-- The gain of a mean of covariances. -/
theorem climbs_mean {c : Y → Mt r → ℝ} : ∀ {l : List (ℝ × Mt r)} {R : Mt r}, 0 ≤ R → (∀ s ∈ l, s.2.PosSemidef) → R + (l.map Prod.snd).sum ≤ 1 → (∀ S : Mt r, 0 ≤ S → S ≤ 1 → Integrable (fun y => c y S) ν) →
    Integrable (fun y => climbs (c y) R l) ν ∧ climbs (fun S => ∫ y, c y S ∂ν) R l = ∫ y, climbs (c y) R l ∂ν
  | [], R, _, _, _, _ => by simp [climbs]
  | s :: l, R, h0, hl, h1, hc => by
    have hl' : ∀ t ∈ l, t.2.PosSemidef := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have ps : 0 ≤ (l.map Prod.snd).sum := by
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact nonneg_iff_posSemidef.mpr (hl' t ht)
    have s0 : 0 ≤ s.2 := nonneg_iff_posSemidef.mpr (hl s List.mem_cons_self)
    rw [List.map_cons, List.sum_cons, ← add_assoc] at h1
    have a0 : 0 ≤ R + s.2 := add_nonneg h0 s0
    have a1 : R + s.2 ≤ 1 := (le_add_of_nonneg_right ps).trans h1
    have r1 : R ≤ 1 := (le_add_of_nonneg_right s0).trans a1
    obtain ⟨i, e⟩ := climbs_mean (l := l) a0 hl' h1 hc
    have j := (((hc _ a0 a1).sub (hc _ h0 r1)).const_mul s.1)
    refine ⟨j.add i, ?_⟩
    simp only [climbs]
    rw [e, ← integral_sub (hc _ a0 a1) (hc _ h0 r1), ← integral_const_mul]
    exact (integral_add j i).symm

theorem gain_mean {c : Y → Mt r → ℝ} (hc : ∀ S : Mt r, 0 ≤ S → S ≤ 1 → Integrable (fun y => c y S) ν) (p : Path r) :
    Integrable (fun y => gain (c y) p) ν ∧ gain (fun S => ∫ y, c y S ∂ν) p = ∫ y, gain (c y) p ∂ν :=
  climbs_mean le_rfl (moves_psd p) (by rw [zero_add, moves_sum]) hc

theorem tame_scale {f : Ev r → ℝ} (h : Tame L B f) {a : ℝ} (ha : 0 ≤ a) : Tame (a * L) (a * B) fun x => a * f x where
  lip x y := by have := mul_le_mul_of_nonneg_left (h.lip x y) ha; linarith
  bdd x := by rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left (h.bdd x) ha

/-- The value of a path for many small rows. -/
theorem price_small (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Tame L B (onScores F y)) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Mt r) = 0) {α : ℝ} (hα : 0 < α) (hs : B / √α ≤ 1 / 8) (p : Path r) :
    |α * rowterm (fun y x => (√α)⁻¹ * F y x) ν p - gain (total F ν) p / 2| ≤ (p.l + 2) * (8 * B ^ 3 / √α) := by
  have sp : 0 < √α := Real.sqrt_pos.mpr hα
  have sq : √α ^ 2 = α := Real.sq_sqrt hα.le
  have one (y : Y) : |chain p.steps (onScores (fun y x => (√α)⁻¹ * F y x) y) 0 - (√α)⁻¹ ^ 2 * gain (agree (onScores F y)) p / 2| ≤ (p.l + 2) * (8 * (B / √α) ^ 3) := by
    have t := tame_scale (hF y) (inv_nonneg.mpr sp.le)
    have w : Within (B / √α) (onScores (fun y x => (√α)⁻¹ * F y x) y) := ⟨t.continuous.measurable, fun x => (t.bdd x).trans_eq (by ring)⟩
    have := path_small hs w t p
    have e1 : ∫ g, onScores (fun y x => (√α)⁻¹ * F y x) y g ∂gau (1 : Mt r) = 0 := by
      change ∫ g, (√α)⁻¹ * onScores F y g ∂gau (1 : Mt r) = 0
      rw [integral_const_mul, cen, mul_zero]
    have e2 : agree (onScores (fun y x => (√α)⁻¹ * F y x) y) = fun R => (√α)⁻¹ ^ 2 * agree (onScores F y) R := funext fun R => agree_smul _ _ R
    rwa [e1, e2, gain_smul, zero_add] at this
  obtain ⟨gi, g⟩ := gain_mean (ν := ν) (fun S h0 h1 => agree_mean_int mF hF h0 h1) p
  have ri : Integrable (fun y => chain p.steps (onScores (fun y x => (√α)⁻¹ * F y x) y) 0) ν :=
    rowterm_int (L := (√α)⁻¹ * L) (B := (√α)⁻¹ * B) (mF.const_mul _) (fun y => tame_scale (hF y) (inv_nonneg.mpr sp.le)) p
  have k1 : α * (√α)⁻¹ ^ 2 = 1 := by rw [inv_pow, sq]; exact mul_inv_cancel₀ hα.ne'
  have e : α * rowterm (fun y x => (√α)⁻¹ * F y x) ν p - gain (total F ν) p / 2 = ∫ y, α * (chain p.steps (onScores (fun y x => (√α)⁻¹ * F y x) y) 0 - (√α)⁻¹ ^ 2 * gain (agree (onScores F y)) p / 2) ∂ν := by
    have i2 : Integrable (fun y => (√α)⁻¹ ^ 2 * gain (agree (onScores F y)) p / 2) ν := (gi.const_mul _).div_const 2
    have g' : gain (total F ν) p = ∫ y, gain (agree (onScores F y)) p ∂ν := g
    rw [integral_const_mul, integral_sub ri i2, integral_div, integral_const_mul, g', rowterm]
    linear_combination ((∫ y, gain (agree (onScores F y)) p ∂ν) / 2) * k1
  rw [e]
  have k : α * ((p.l + 2) * (8 * (B / √α) ^ 3)) = (p.l + 2) * (8 * B ^ 3 / √α) := by
    have : α * (B / √α) ^ 3 = B ^ 3 / √α := by
      rw [div_pow, pow_succ (√α) 2, sq]; field_simp
    linear_combination (8 * ((p.l:ℝ) + 2)) * this
  refine mean_le fun y => ?_
  rw [abs_mul, abs_of_pos hα, ← k]
  exact mul_le_mul_of_nonneg_left (one y) hα.le

/-- **The pressure formula for many small rows.** -/
theorem cold_limit (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Tame L B (onScores F y)) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Mt r) = 0) :
    Tendsto (fun α : ℝ => infimum (fun y x => (√α)⁻¹ * F y x) ν α) atTop (𝓝 (cold (total F ν))) := by
  have cap := total_cap (ν := ν) hF
  have sm (C : ℝ) : Tendsto (fun α : ℝ => C / √α) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have mF' (α : ℝ) : Measurable (Function.uncurry fun (y : Y) x => (√α)⁻¹ * F y x) := mF.const_mul _
  have tF (α : ℝ) (y : Y) : Tame ((√α)⁻¹ * L) ((√α)⁻¹ * B) (onScores (fun y x => (√α)⁻¹ * F y x) y) := tame_scale (hF y) (by positivity)
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- upper bound from one good path
  obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (show cold (total F ν) < cold (total F ν) + ε / 2 by linarith)
  -- lower bound from paths with equal steps
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * (r * L ^ 2) / ε)
  have hJ1 : r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) < ε / 2 := by
    push_cast
    rw [div_lt_iff₀ hε] at hJ
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have e1 := (sm B).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num))
  have e2 := (sm (8 * B ^ 3)).const_mul ((p.l:ℝ) + 2)
  have e3 := (sm (8 * B ^ 3)).const_mul ((J:ℝ) + 2)
  rw [mul_zero] at e2 e3
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop (0:ℝ)).and (e1.and ((e2.eventually (gt_mem_nhds (half_pos hε))).and (e3.eventually (gt_mem_nhds (half_pos hε))))))
  refine ⟨N, fun α hα => ?_⟩
  obtain ⟨α0, a1, a2, a3⟩ := hN α hα.le
  have up : infimum (fun y x => (√α)⁻¹ * F y x) ν α < cold (total F ν) + ε := by
    have a := ciInf_le (infimum_bdd (ν := ν) (tF α) α0.le) p
    have b := (abs_le.mp (price_small (ν := ν) mF hF cen α0 a1.le p)).2
    unfold infimum
    linarith
  have down : cold (total F ν) - ε < infimum (fun y x => (√α)⁻¹ * F y x) ν α := by
    have a := (equal_steps (ν := ν) (mF' α) (tF α) α0.le (Nat.succ_pos J)).2
    have : Nonempty (EqualPath r (J + 1)) := ⟨⟨(Path.trivial r).grid J, rfl, fun _ => rfl⟩⟩
    have b : cold (total F ν) - (J + 2) * (8 * B ^ 3 / √α) ≤ ⨅ p : EqualPath r (J + 1), p.1.A + α * rowterm (fun y x => (√α)⁻¹ * F y x) ν p.1 := le_ciInf fun q => by
      have c := (abs_le.mp (price_small (ν := ν) mF hF cen α0 a1.le q.1)).1
      have d := cold_le cap q.1
      have e : (q.1.l : ℝ) = J := by have := q.2.1; exact_mod_cast Nat.succ_injective this
      rw [e] at c
      linarith
    have k : α * r * ((√α)⁻¹ * L) ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) = r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ)) := by
      have : α * (√α)⁻¹ ^ 2 = 1 := by rw [inv_pow, Real.sq_sqrt α0.le]; exact mul_inv_cancel₀ α0.ne'
      rw [mul_pow]
      linear_combination (r * L ^ 2 / (2 * ((J + 1 : ℕ) : ℝ))) * this
    rw [k] at a
    linarith
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
end limit
end GaussianCenters
#print axioms GaussianCenters.gain_eq
#print axioms GaussianCenters.cold_limit
