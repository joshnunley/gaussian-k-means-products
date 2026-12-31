import FiveCold
import FiveMerge
import PursuitTheoremOne
import PursuitTeacherLaw
/-! **Many rows per dimension.** Rows of size `√(d/n)` are merged into rows whose number is a large
multiple of the dimension. The pressure formula applies to those, and gives the limit. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open Projection.Law
open Projection.Gibbs (St fr onScores onScores_meas infimum logpart fr_embed gauss)
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ} {d : ℕ}

/-- The scores of a frame at a Gaussian row are standard Gaussian. -/
theorem frame_gauss {m r : ℕ} (h : r ≤ m) {Q : Matrix (Fin m) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) : MeasurePreserving (fun x : Fin m → ℝ => Qᵀ *ᵥ x) (gauss (Fin m)) (gauss (Fin r)) := by
  obtain ⟨P, _, _, hs⟩ := Projection.Teacher.exists_complement (Nat.add_sub_cancel' h) hQ
  exact measurePreserving_fst.comp (Projection.Teacher.row_split (Nat.add_sub_cancel' h) hs)

/-- The value of one row with its mark at a frame. -/
def rowval (F : Y → (Fin r → ℝ) → ℝ) (z : Y × (Fin d → ℝ)) (u : St d (Fin r)) : ℝ := F z.1 ((fr u)ᵀ *ᵥ z.2)

theorem frame_score {f : (Fin r → ℝ) → ℝ} (h : r ≤ d) (u : St d (Fin r)) (mf : Measurable f) : ∫ x, f ((fr u)ᵀ *ᵥ x) ∂gauss (Fin d) = ∫ x, f x ∂gauss (Fin r) := by
  have p := frame_gauss (r := r) h (Q := fr u) u.2
  rw [← p.map_eq, integral_map p.measurable.aemeasurable mf.aestronglyMeasurable]

theorem gau_gauss {f : (Fin r → ℝ) → ℝ} (mf : Measurable f) : ∫ x, f x.ofLp ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = ∫ x, f x ∂gauss (Fin r) := by
  have e : gau (1 : Matrix (Fin r) (Fin r) ℝ) = (gauss (Fin r)).map (toLp 2) := by
    rw [map_pi_eq_stdGaussian, ← multivariateGaussian_zero_one]
  have mg : Measurable fun x : EuclideanSpace ℝ (Fin r) => f x.ofLp := mf.comp (PiLp.continuous_ofLp 2 _).measurable
  rw [e, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable mg.aestronglyMeasurable]

theorem rowval_row (h : r ≤ d) (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0) :
    Row (ν.prod (gauss (Fin d))) (rowval (d := d) F) B where
  meas := by
    have m : Measurable fun p : (Y × (Fin d → ℝ)) × St d (Fin r) => (fr p.2)ᵀ *ᵥ p.1.2 := by
      refine measurable_pi_lambda _ fun a => ?_
      simp only [mulVec, dotProduct, transpose_apply]
      refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ ((measurable_pi_apply i).comp measurable_fst.snd)
      exact (Projection.Gibbs.fr_meas i a).comp measurable_snd
    exact mF.comp (measurable_fst.fst.prodMk m)
  bdd z u := hB _ _
  mean u := by
    have m : Measurable fun z : Y × (Fin d → ℝ) => F z.1 ((fr u)ᵀ *ᵥ z.2) := mF.comp (measurable_fst.prodMk ((frame_gauss (r := r) h (Q := fr u) u.2).measurable.comp measurable_snd))
    have i : Integrable (fun z : Y × (Fin d → ℝ) => F z.1 ((fr u)ᵀ *ᵥ z.2)) (ν.prod (gauss (Fin d))) := bdd_int m fun z => hB _ _
    change ∫ z : Y × (Fin d → ℝ), F z.1 ((fr u)ᵀ *ᵥ z.2) ∂(ν.prod (gauss (Fin d))) = 0
    rw [integral_prod _ i]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have my : Measurable (F y) := mF.comp measurable_prodMk_left
    change ∫ x, F y ((fr u)ᵀ *ᵥ x) ∂gauss (Fin d) = 0
    rw [frame_score h u my, ← gau_gauss my]
    exact cen y

/-- The mean log normalizer of `n` rows of size `a`. -/
def press (F : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) (ρ : Measure (St d (Fin r))) (n : ℕ) (a : ℝ) : ℝ :=
  rowlist ρ (ν.prod (gauss (Fin d))) (rowval F) (List.replicate n a) fun _ => 0

variable {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ]

theorem press_pi (h : r ≤ d) (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0) (n : ℕ) (a : ℝ) :
    press F ν ρ n a = ∫ z : Fin n → Y × (Fin d → ℝ), lz ρ (fun u => ∑ i, a * rowval F (z i) u) ∂Measure.pi fun _ => ν.prod (gauss (Fin d)) := by
  have := (rowval_row (ν := ν) h mF hB cen).list_pi (σ := ρ) a n (w := fun _ => 0) measurable_const (C := 0) (fun _ => by simp)
  simp only [zero_add] at this
  exact this

theorem press_logpart [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] (h : r ≤ d) (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0) (n : ℕ) (a : ℝ) :
    press F ν ρ n a = ∫ z, logpart (ρ.map fr) (fun y x => a * F y x) z.1 z.2 ∂(Measure.pi fun _ : Fin n => ν).prod (gaussMatrix n d) := by
  have p := measurePreserving_arrowProdEquivProdArrow Y (Fin d → ℝ) (Fin n) (fun _ => ν) fun _ => gauss (Fin d)
  rw [press_pi h mF hB cen]
  have mL := Projection.Gibbs.logpart_meas (ρ := ρ) (n := n) (F := fun y x => a * F y x) (mF.const_mul a)
  refine Eq.trans ?_ (p.integral_comp' (g := fun z => logpart (ρ.map fr) (fun y x => a * F y x) z.1 z.2))
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change lz ρ _ = Real.log (∫ U, _ ∂ρ.map fr)
  rw [fr_embed.integral_map]
  rfl

theorem press_near (h : r ≤ d) (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (cen : ∀ y, ∫ g, onScores F y g ∂gau (1 : Matrix (Fin r) (Fin r) ℝ) = 0) (n : ℕ) (a b : ℝ) :
    |press F ν ρ n a - press F ν ρ n b| ≤ n * (|a - b| * B) := by
  have R := rowval_row (ν := ν) h mF hB cen
  rw [press_pi h mF hB cen, press_pi h mF hB cen]
  have mm (c : ℝ) : Measurable fun z : Fin n → Y × (Fin d → ℝ) => lz ρ (fun u => ∑ i, c * rowval F (z i) u) := by
    have : Measurable (Function.uncurry fun (z : Fin n → Y × (Fin d → ℝ)) u => ∑ i, c * rowval F (z i) u) := Finset.measurable_fun_sum _ fun i _ => by
      have e : Measurable fun p : (Fin n → Y × (Fin d → ℝ)) × St d (Fin r) => (p.1 i, p.2) := ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact (R.meas.comp e).const_mul c
    exact R.list_meas (σ := ρ) [] this
  have mu (c : ℝ) (z : Fin n → Y × (Fin d → ℝ)) : Measurable fun u => ∑ i, c * rowval F (z i) u := Finset.measurable_fun_sum _ fun i _ => (R.left _).const_mul c
  have bu (c : ℝ) (z : Fin n → Y × (Fin d → ℝ)) (u) : |∑ i, c * rowval F (z i) u| ≤ n * (|c| * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (abs_mul c _).le.trans (mul_le_mul_of_nonneg_left (R.bdd _ _) (abs_nonneg _))).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have ii (c : ℝ) := bdd_int (P := Measure.pi fun _ : Fin n => ν.prod (gauss (Fin d))) (mm c) fun z => lz_bound (mu c z) (bu c z)
  rw [← integral_sub (ii a) (ii b)]
  refine mean_le fun z => Projection.Gibbs.log_close (mu a z) (mu b z) (bu a z) (bu b z) fun u => ?_
  rw [← Finset.sum_sub_distrib]
  have s : ∑ i, |a * rowval F (z i) u - b * rowval F (z i) u| ≤ ∑ _i : Fin n, |a - b| * B := Finset.sum_le_sum fun i _ => by
    rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (R.bdd _ _) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (s.trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
end GaussianCenters
#print axioms GaussianCenters.press_logpart
#print axioms GaussianCenters.press_near
