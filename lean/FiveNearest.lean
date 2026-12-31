import FiveProc
import FiveChoose
/-! **A measurable nearest optimum.** -/
open MeasureTheory Set Filter Matrix WithLp
open Projection.Law Projection
open Projection.Gibbs (St fr)
open scoped Topology RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianCenters
variable {d r : ℕ} {e : Fin (r + 1) → Ev r}

/-- The squared distance of a tuple of sites to the simplex placed by a matrix. -/
def loss (a : ℝ) (e : Fin (r + 1) → Ev r) (A : Fin (r + 1) → Ev d) (U : Matrix (Fin d) (Fin r) ℝ) : ℝ := ∑ j, ‖A j - toLp 2 (a • (U *ᵥ (e j).ofLp))‖ ^ 2

theorem loss_sites (a : ℝ) (e : Fin (r + 1) → Ev r) (A : Fin (r + 1) → Ev d) (u : St d (Fin r)) : loss a e A (fr u) = ∑ j, ‖A j - sites a e u j‖ ^ 2 := rfl

theorem loss_cont (a : ℝ) (e : Fin (r + 1) → Ev r) : Continuous fun p : (Fin (r + 1) → Ev d) × Matrix (Fin d) (Fin r) ℝ => loss a e p.1 p.2 := by
  unfold loss
  refine continuous_finsetSum _ fun j _ => ?_
  have : Continuous fun p : (Fin (r + 1) → Ev d) × Matrix (Fin d) (Fin r) ℝ => (toLp 2 (a • (p.2 *ᵥ (e j).ofLp)) : Ev d) :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_snd.matrix_mulVec continuous_const).const_smul a)
  exact ((((continuous_apply j).comp continuous_fst).sub this).norm).pow 2

/-- The matrix with given coordinates. -/
def grid (y : Fin (d * r) → ℝ) : Matrix (Fin d) (Fin r) ℝ := of fun i j => y (finProdFinEquiv (i, j))

theorem grid_cont : Continuous (grid : (Fin (d * r) → ℝ) → Matrix (Fin d) (Fin r) ℝ) := continuous_matrix fun _ _ => continuous_apply _

theorem grid_onto (U : Matrix (Fin d) (Fin r) ℝ) : grid (fun p => U (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) = U := by
  ext i j; simp [grid]

theorem frame_entry {U : Matrix (Fin d) (Fin r) ℝ} (h : Uᵀ * U = 1) (i j) : U i j ∈ Icc (-1 : ℝ) 1 := by
  have a := congrFun (congrFun h j) j
  rw [mul_apply, one_apply_eq] at a
  simp only [transpose_apply] at a
  have b := Finset.single_le_sum (f := fun x => U x j * U x j) (fun x _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [a] at b
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp (by rw [sq]; exact b))

attribute [local irreducible] loss

/-- The coordinates of frames. -/
def frameset (d r : ℕ) : Set (Fin (d * r) → ℝ) := {y | (grid y : Matrix (Fin d) (Fin r) ℝ)ᵀ * grid y = 1}

theorem frameset_closed : IsClosed (frameset d r) := isClosed_eq (grid_cont.matrix_transpose.matrix_mul grid_cont) continuous_const

theorem frameset_box {y : Fin (d * r) → ℝ} (hy : y ∈ frameset d r) (i) : y i ∈ Icc (-1 : ℝ) 1 := by
  have := frame_entry (U := grid y) hy (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  have e : (grid y : Matrix (Fin d) (Fin r) ℝ) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 = y i := by
    change y (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2)) = y i
    rw [Prod.mk.eta, Equiv.apply_symm_apply]
  rwa [e] at this

theorem frameset_compact : IsCompact (frameset d r) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset frameset_closed fun _ hy i _ => frameset_box hy i

/-- The coordinates of a frame. -/
def coords (u : St d (Fin r)) : Fin (d * r) → ℝ := fun p => fr u (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

theorem coords_grid (u : St d (Fin r)) : grid (coords u) = fr u := grid_onto _

theorem coords_mem (u : St d (Fin r)) : coords u ∈ frameset d r := by
  change (grid (coords u))ᵀ * grid (coords u) = 1
  rw [coords_grid]; exact u.2

theorem loss_grid (a : ℝ) (e : Fin (r + 1) → Ev r) : Continuous fun p : (Fin (r + 1) → Ev d) × (Fin (d * r) → ℝ) => loss a e p.1 (grid p.2) :=
  by
  have cg : Continuous fun p : (Fin (r + 1) → Ev d) × (Fin (d * r) → ℝ) => (grid p.2 : Matrix (Fin d) (Fin r) ℝ) := (grid_cont (d := d) (r := r)).comp continuous_snd
  exact (loss_cont (d := d) a e).comp (Continuous.prodMk continuous_fst cg)

/-- The relation between a tuple and its nearest frames. -/
def nearrel (a : ℝ) (e : Fin (r + 1) → Ev r) (d : ℕ) : Set ((Fin (r + 1) → Ev d) × (Fin (d * r) → ℝ)) :=
  {p | p.2 ∈ frameset d r} ∩ ⋂ z ∈ frameset d r, {p | loss a e p.1 (grid p.2) ≤ loss a e p.1 (grid z)}

theorem nearrel_closed (a : ℝ) (e : Fin (r + 1) → Ev r) : IsClosed (nearrel a e d) := by
  have c1 : IsClosed {p : (Fin (r + 1) → Ev d) × (Fin (d * r) → ℝ) | p.2 ∈ frameset d r} := (frameset_closed (d := d) (r := r)).preimage continuous_snd
  have c2 (z : Fin (d * r) → ℝ) : IsClosed {p : (Fin (r + 1) → Ev d) × (Fin (d * r) → ℝ) | loss a e p.1 (grid p.2) ≤ loss a e p.1 (grid z)} := by
    let g : (Fin (r + 1) → Ev d) × (Fin (d * r) → ℝ) → (Fin (r + 1) → Ev d) × Matrix (Fin d) (Fin r) ℝ := fun p => (p.1, grid z)
    have cg : Continuous g := continuous_fst.prodMk continuous_const
    exact isClosed_le (loss_grid a e) ((loss_cont (d := d) a e).comp cg)
  exact c1.inter (isClosed_biInter fun z _ => c2 z)

theorem nearrel_full (hd : r ≤ d) (a : ℝ) (e : Fin (r + 1) → Ev r) (A : Fin (r + 1) → Ev d) : ∃ y, (A, y) ∈ nearrel a e d := by
  obtain ⟨u⟩ := state_nonempty hd
  let g : (Fin (d * r) → ℝ) → (Fin (r + 1) → Ev d) × Matrix (Fin d) (Fin r) ℝ := fun y => (A, grid y)
  have cg : Continuous g := continuous_const.prodMk (grid_cont (d := d) (r := r))
  have c : Continuous fun y : Fin (d * r) → ℝ => loss a e A (grid y) := (loss_cont (d := d) a e).comp cg
  obtain ⟨y, y1, y2⟩ := (frameset_compact (d := d) (r := r)).exists_isMinOn ⟨_, coords_mem u⟩ c.continuousOn
  exact ⟨y, y1, mem_iInter₂.mpr fun z hz => y2 hz⟩

/-- **The nearest optimum as a measurable function of the sites.** -/
theorem exists_nearest (hd : r ≤ d) (a : ℝ) (e : Fin (r + 1) → Ev r) : ∃ q : (Fin (r + 1) → Ev d) → St d (Fin r), Measurable q ∧
    ∀ A u, ∑ j, ‖A j - sites a e (q A) j‖ ^ 2 ≤ ∑ j, ‖A j - sites a e u j‖ ^ 2 := by
  obtain ⟨g, mg, hg⟩ := choose_box (d * r) (nearrel a e d) (nearrel_closed a e) 1 fun p hp i => frameset_box hp.1 i
  have good (A) : (A, g A) ∈ nearrel a e d := hg A (nearrel_full hd a e A)
  refine ⟨fun A => Projection.Gibbs.St.mk (grid (g A)) (good A).1, ?_, fun A u => ?_⟩
  · refine Measurable.subtype_mk ?_
    exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (measurable_pi_apply (finProdFinEquiv (i, j))).comp mg
  · have := mem_iInter₂.mp (good A).2 (coords u) (coords_mem u)
    change loss a e A (grid (g A)) ≤ loss a e A (grid (coords u)) at this
    rw [coords_grid] at this
    exact ((loss_sites a e A (Projection.Gibbs.St.mk (grid (g A)) (good A).1)).symm.trans_le this).trans_eq (loss_sites a e A u)
end GaussianCenters
#print axioms GaussianCenters.exists_nearest
