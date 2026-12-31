import FiveCone
/-! **The integrals over products of cones** for three and four centers: differential equations in the correlation. Written by a script from the linear algebra. -/
open MeasureTheory Set Filter Matrix
open scoped Topology
set_option linter.unusedVariables false
noncomputable section
namespace GaussianCenters

theorem mass_flow {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (aff : ∀ t, Q t = Q 0 - t • R) {s : ℝ} (st : Stout (Q s)) :
    HasDerivAt (fun s => mass (Q s)) ((∑ i, ∑ j, R i j * mean2 (Q s) i j) / 2) s := by
  have a := mass_deriv (P := Q 0) (R := R) (s := s) (by rw [← aff]; exact st)
  simp only [← aff] at a
  exact a

theorem mass_pair {q : Matrix (Fin 2) (Fin 2) ℝ} {z : ℝ} (h0 : q 0 0 = 1) (h1 : q 1 1 = 1) (h2 : q 0 1 = -z) (h3 : q 1 0 = -z) : mass q = arcs z := by
  have : q = 1 - z • swap2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [swap2, h0, h1, h2, h3]
  rw [arcs, this]

theorem row4 {Q : Matrix (Fin 4) (Fin 4) ℝ} (sy : Q.IsSymm) (st : Stout Q) (i : Fin 4) (l : Fin 3) :
    Q i 0 * mean2 Q (i.succAbove l) 0 + Q i 1 * mean2 Q (i.succAbove l) 1 + Q i 2 * mean2 Q (i.succAbove l) 2 + Q i 3 * mean2 Q (i.succAbove l) 3 = mean1 (minor Q i) l :=
  (Fin.sum_univ_four _).symm.trans (parts_two (n := 3) sy st i l)
theorem row4' {Q : Matrix (Fin 4) (Fin 4) ℝ} (sy : Q.IsSymm) (st : Stout Q) (i : Fin 4) :
    Q i 0 * mean2 Q i 0 + Q i 1 * mean2 Q i 1 + Q i 2 * mean2 Q i 2 + Q i 3 * mean2 Q i 3 = mass Q :=
  (Fin.sum_univ_four _).symm.trans (parts_same (n := 3) sy st i)
theorem row3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (sy : Q.IsSymm) (st : Stout Q) (i : Fin 3) :
    Q i 0 * mean1 Q 0 + Q i 1 * mean1 Q 1 + Q i 2 * mean1 Q 2 = mass (minor Q i) :=
  (Fin.sum_univ_three _).symm.trans (parts_one (n := 2) sy st i)

/-- The form for three centers. -/
def planeQ (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1/2, -s, s/2; -1/2, 1, s/2, -s; -s, s/2, 1, -1/2; s/2, -s, -1/2, 1]
theorem planeQ_symm (s : ℝ) : (planeQ s).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem planeQ_deriv {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (st : Stout (planeQ s)) : HasDerivAt (fun s => mass (planeQ s)) ((2 * s * mass (planeQ s) + 8 / 3 * arcs s + 4 / 3 * arcs (-(s / 2))) / (1 - s ^ 2)) s := by
  have sy := planeQ_symm s
  have aff : ∀ t, planeQ t = planeQ 0 - t • !![0, 0, 1, -1/2; 0, 0, -1/2, 1; 1, -1/2, 0, 0; -1/2, 1, 0, 0] := fun t => by ext i j; fin_cases i <;> fin_cases j <;> simp [planeQ] <;> ring
  have hc : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hc' : 1 - s ≠ 0 := by linarith [hs.2]
  have hc1 : s - 1 ≠ 0 := by linarith [hs.2]
  have hc2 : s + 1 ≠ 0 := by linarith [hs.1]
  have d0 : (1) * mean2 (planeQ s) 0 0 + (-1/2) * mean2 (planeQ s) 0 1 + (-s) * mean2 (planeQ s) 0 2 + (s/2) * mean2 (planeQ s) 0 3 = mass (planeQ s) := row4' sy st 0
  have h02 : (1) * mean2 (planeQ s) 2 0 + (-1/2) * mean2 (planeQ s) 2 1 + (-s) * mean2 (planeQ s) 2 2 + (s/2) * mean2 (planeQ s) 2 3 = mean1 (minor (planeQ s) 0) 1 := row4 sy st 0 1
  have d1 : (-1/2) * mean2 (planeQ s) 1 0 + (1) * mean2 (planeQ s) 1 1 + (s/2) * mean2 (planeQ s) 1 2 + (-s) * mean2 (planeQ s) 1 3 = mass (planeQ s) := row4' sy st 1
  have h13 : (-1/2) * mean2 (planeQ s) 3 0 + (1) * mean2 (planeQ s) 3 1 + (s/2) * mean2 (planeQ s) 3 2 + (-s) * mean2 (planeQ s) 3 3 = mean1 (minor (planeQ s) 1) 2 := row4 sy st 1 2
  have d2 : (-s) * mean2 (planeQ s) 2 0 + (s/2) * mean2 (planeQ s) 2 1 + (1) * mean2 (planeQ s) 2 2 + (-1/2) * mean2 (planeQ s) 2 3 = mass (planeQ s) := row4' sy st 2
  have h20 : (-s) * mean2 (planeQ s) 0 0 + (s/2) * mean2 (planeQ s) 0 1 + (1) * mean2 (planeQ s) 0 2 + (-1/2) * mean2 (planeQ s) 0 3 = mean1 (minor (planeQ s) 2) 0 := row4 sy st 2 0
  have d3 : (s/2) * mean2 (planeQ s) 3 0 + (-s) * mean2 (planeQ s) 3 1 + (-1/2) * mean2 (planeQ s) 3 2 + (1) * mean2 (planeQ s) 3 3 = mass (planeQ s) := row4' sy st 3
  have h31 : (s/2) * mean2 (planeQ s) 1 0 + (-s) * mean2 (planeQ s) 1 1 + (-1/2) * mean2 (planeQ s) 1 2 + (1) * mean2 (planeQ s) 1 3 = mean1 (minor (planeQ s) 3) 1 := row4 sy st 3 1
  have p00 : (1) * mean1 (minor (planeQ s) 0) 0 + (s/2) * mean1 (minor (planeQ s) 0) 1 + (-s) * mean1 (minor (planeQ s) 0) 2 = arcs (1/2) := (row3 (minor_symm sy 0) (st.minor sy 0) 0).trans (mass_pair rfl rfl (show ((-1/2) : ℝ) = -(1/2) by ring) (show ((-1/2) : ℝ) = -(1/2) by ring))
  have p01 : (s/2) * mean1 (minor (planeQ s) 0) 0 + (1) * mean1 (minor (planeQ s) 0) 1 + (-1/2) * mean1 (minor (planeQ s) 0) 2 = arcs (s) := (row3 (minor_symm sy 0) (st.minor sy 0) 1).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p02 : (-s) * mean1 (minor (planeQ s) 0) 0 + (-1/2) * mean1 (minor (planeQ s) 0) 1 + (1) * mean1 (minor (planeQ s) 0) 2 = arcs (-(s / 2)) := (row3 (minor_symm sy 0) (st.minor sy 0) 2).trans (mass_pair rfl rfl (show ((s/2) : ℝ) = -(-(s / 2)) by ring) (show ((s/2) : ℝ) = -(-(s / 2)) by ring))
  have b02 : mean1 (minor (planeQ s) 0) 1 = ((4) / (3)) * arcs (s) + ((2) / (3)) * arcs (-(s / 2)) := by
    linear_combination (norm := (field_simp; ring)) ((4) / (3)) * p01 + ((2) / (3)) * p02
  have p10 : (1) * mean1 (minor (planeQ s) 1) 0 + (-s) * mean1 (minor (planeQ s) 1) 1 + (s/2) * mean1 (minor (planeQ s) 1) 2 = arcs (1/2) := (row3 (minor_symm sy 1) (st.minor sy 1) 0).trans (mass_pair rfl rfl (show ((-1/2) : ℝ) = -(1/2) by ring) (show ((-1/2) : ℝ) = -(1/2) by ring))
  have p11 : (-s) * mean1 (minor (planeQ s) 1) 0 + (1) * mean1 (minor (planeQ s) 1) 1 + (-1/2) * mean1 (minor (planeQ s) 1) 2 = arcs (-(s / 2)) := (row3 (minor_symm sy 1) (st.minor sy 1) 1).trans (mass_pair rfl rfl (show ((s/2) : ℝ) = -(-(s / 2)) by ring) (show ((s/2) : ℝ) = -(-(s / 2)) by ring))
  have p12 : (s/2) * mean1 (minor (planeQ s) 1) 0 + (-1/2) * mean1 (minor (planeQ s) 1) 1 + (1) * mean1 (minor (planeQ s) 1) 2 = arcs (s) := (row3 (minor_symm sy 1) (st.minor sy 1) 2).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have b13 : mean1 (minor (planeQ s) 1) 2 = ((2) / (3)) * arcs (-(s / 2)) + ((4) / (3)) * arcs (s) := by
    linear_combination (norm := (field_simp; ring)) ((2) / (3)) * p11 + ((4) / (3)) * p12
  have p20 : (1) * mean1 (minor (planeQ s) 2) 0 + (-1/2) * mean1 (minor (planeQ s) 2) 1 + (s/2) * mean1 (minor (planeQ s) 2) 2 = arcs (s) := (row3 (minor_symm sy 2) (st.minor sy 2) 0).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p21 : (-1/2) * mean1 (minor (planeQ s) 2) 0 + (1) * mean1 (minor (planeQ s) 2) 1 + (-s) * mean1 (minor (planeQ s) 2) 2 = arcs (-(s / 2)) := (row3 (minor_symm sy 2) (st.minor sy 2) 1).trans (mass_pair rfl rfl (show ((s/2) : ℝ) = -(-(s / 2)) by ring) (show ((s/2) : ℝ) = -(-(s / 2)) by ring))
  have p22 : (s/2) * mean1 (minor (planeQ s) 2) 0 + (-s) * mean1 (minor (planeQ s) 2) 1 + (1) * mean1 (minor (planeQ s) 2) 2 = arcs (1/2) := (row3 (minor_symm sy 2) (st.minor sy 2) 2).trans (mass_pair rfl rfl (show ((-1/2) : ℝ) = -(1/2) by ring) (show ((-1/2) : ℝ) = -(1/2) by ring))
  have b20 : mean1 (minor (planeQ s) 2) 0 = ((4) / (3)) * arcs (s) + ((2) / (3)) * arcs (-(s / 2)) := by
    linear_combination (norm := (field_simp; ring)) ((4) / (3)) * p20 + ((2) / (3)) * p21
  have p30 : (1) * mean1 (minor (planeQ s) 3) 0 + (-1/2) * mean1 (minor (planeQ s) 3) 1 + (-s) * mean1 (minor (planeQ s) 3) 2 = arcs (-(s / 2)) := (row3 (minor_symm sy 3) (st.minor sy 3) 0).trans (mass_pair rfl rfl (show ((s/2) : ℝ) = -(-(s / 2)) by ring) (show ((s/2) : ℝ) = -(-(s / 2)) by ring))
  have p31 : (-1/2) * mean1 (minor (planeQ s) 3) 0 + (1) * mean1 (minor (planeQ s) 3) 1 + (s/2) * mean1 (minor (planeQ s) 3) 2 = arcs (s) := (row3 (minor_symm sy 3) (st.minor sy 3) 1).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p32 : (-s) * mean1 (minor (planeQ s) 3) 0 + (s/2) * mean1 (minor (planeQ s) 3) 1 + (1) * mean1 (minor (planeQ s) 3) 2 = arcs (1/2) := (row3 (minor_symm sy 3) (st.minor sy 3) 2).trans (mass_pair rfl rfl (show ((-1/2) : ℝ) = -(1/2) by ring) (show ((-1/2) : ℝ) = -(1/2) by ring))
  have b31 : mean1 (minor (planeQ s) 3) 1 = ((2) / (3)) * arcs (-(s / 2)) + ((4) / (3)) * arcs (s) := by
    linear_combination (norm := (field_simp; ring)) ((2) / (3)) * p30 + ((4) / (3)) * p31
  refine (mass_flow aff st).congr_deriv ?_
  have k : (∑ i, ∑ j, (!![0, 0, 1, -1/2; 0, 0, -1/2, 1; 1, -1/2, 0, 0; -1/2, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j * mean2 (planeQ s) i j) / 2 = (1/2) * mean2 (planeQ s) 0 2 + (-1/4) * mean2 (planeQ s) 0 3 + (-1/4) * mean2 (planeQ s) 1 2 + (1/2) * mean2 (planeQ s) 1 3 + (1/2) * mean2 (planeQ s) 2 0 + (-1/4) * mean2 (planeQ s) 2 1 + (-1/4) * mean2 (planeQ s) 3 0 + (1/2) * mean2 (planeQ s) 3 1 := by
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]; ring
  rw [k]
  linear_combination (norm := (field_simp; ring)) ((-s) / (2*(s - 1)*(s + 1))) * d0 + ((-1) / (2*(s - 1)*(s + 1))) * h02 + ((-s) / (2*(s - 1)*(s + 1))) * d1 + ((-1) / (2*(s - 1)*(s + 1))) * h13 + ((-s) / (2*(s - 1)*(s + 1))) * d2 + ((-1) / (2*(s - 1)*(s + 1))) * h20 + ((-s) / (2*(s - 1)*(s + 1))) * d3 + ((-1) / (2*(s - 1)*(s + 1))) * h31 + ((-1) / (2*(s - 1)*(s + 1))) * b02 + ((-1) / (2*(s - 1)*(s + 1))) * b13 + ((-1) / (2*(s - 1)*(s + 1))) * b20 + ((-1) / (2*(s - 1)*(s + 1))) * b31

/-- Two equal faces of the cone for four centers. -/
def sameQ (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1/3, -s, s/3; -1/3, 1, s/3, -s; -s, s/3, 1, -1/3; s/3, -s, -1/3, 1]
theorem sameQ_symm (s : ℝ) : (sameQ s).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem sameQ_deriv {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (st : Stout (sameQ s)) : HasDerivAt (fun s => mass (sameQ s)) ((2 * s * mass (sameQ s) + 9 / 4 * arcs s + 3 / 4 * arcs (-(s / 3))) / (1 - s ^ 2)) s := by
  have sy := sameQ_symm s
  have aff : ∀ t, sameQ t = sameQ 0 - t • !![0, 0, 1, -1/3; 0, 0, -1/3, 1; 1, -1/3, 0, 0; -1/3, 1, 0, 0] := fun t => by ext i j; fin_cases i <;> fin_cases j <;> simp [sameQ] <;> ring
  have hc : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hc' : 1 - s ≠ 0 := by linarith [hs.2]
  have hc1 : s - 1 ≠ 0 := by linarith [hs.2]
  have hc2 : s + 1 ≠ 0 := by linarith [hs.1]
  have d0 : (1) * mean2 (sameQ s) 0 0 + (-1/3) * mean2 (sameQ s) 0 1 + (-s) * mean2 (sameQ s) 0 2 + (s/3) * mean2 (sameQ s) 0 3 = mass (sameQ s) := row4' sy st 0
  have h02 : (1) * mean2 (sameQ s) 2 0 + (-1/3) * mean2 (sameQ s) 2 1 + (-s) * mean2 (sameQ s) 2 2 + (s/3) * mean2 (sameQ s) 2 3 = mean1 (minor (sameQ s) 0) 1 := row4 sy st 0 1
  have d1 : (-1/3) * mean2 (sameQ s) 1 0 + (1) * mean2 (sameQ s) 1 1 + (s/3) * mean2 (sameQ s) 1 2 + (-s) * mean2 (sameQ s) 1 3 = mass (sameQ s) := row4' sy st 1
  have h13 : (-1/3) * mean2 (sameQ s) 3 0 + (1) * mean2 (sameQ s) 3 1 + (s/3) * mean2 (sameQ s) 3 2 + (-s) * mean2 (sameQ s) 3 3 = mean1 (minor (sameQ s) 1) 2 := row4 sy st 1 2
  have d2 : (-s) * mean2 (sameQ s) 2 0 + (s/3) * mean2 (sameQ s) 2 1 + (1) * mean2 (sameQ s) 2 2 + (-1/3) * mean2 (sameQ s) 2 3 = mass (sameQ s) := row4' sy st 2
  have h20 : (-s) * mean2 (sameQ s) 0 0 + (s/3) * mean2 (sameQ s) 0 1 + (1) * mean2 (sameQ s) 0 2 + (-1/3) * mean2 (sameQ s) 0 3 = mean1 (minor (sameQ s) 2) 0 := row4 sy st 2 0
  have d3 : (s/3) * mean2 (sameQ s) 3 0 + (-s) * mean2 (sameQ s) 3 1 + (-1/3) * mean2 (sameQ s) 3 2 + (1) * mean2 (sameQ s) 3 3 = mass (sameQ s) := row4' sy st 3
  have h31 : (s/3) * mean2 (sameQ s) 1 0 + (-s) * mean2 (sameQ s) 1 1 + (-1/3) * mean2 (sameQ s) 1 2 + (1) * mean2 (sameQ s) 1 3 = mean1 (minor (sameQ s) 3) 1 := row4 sy st 3 1
  have p00 : (1) * mean1 (minor (sameQ s) 0) 0 + (s/3) * mean1 (minor (sameQ s) 0) 1 + (-s) * mean1 (minor (sameQ s) 0) 2 = arcs (1/3) := (row3 (minor_symm sy 0) (st.minor sy 0) 0).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have p01 : (s/3) * mean1 (minor (sameQ s) 0) 0 + (1) * mean1 (minor (sameQ s) 0) 1 + (-1/3) * mean1 (minor (sameQ s) 0) 2 = arcs (s) := (row3 (minor_symm sy 0) (st.minor sy 0) 1).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p02 : (-s) * mean1 (minor (sameQ s) 0) 0 + (-1/3) * mean1 (minor (sameQ s) 0) 1 + (1) * mean1 (minor (sameQ s) 0) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 0) (st.minor sy 0) 2).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have b02 : mean1 (minor (sameQ s) 0) 1 = ((9) / (8)) * arcs (s) + ((3) / (8)) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((9) / (8)) * p01 + ((3) / (8)) * p02
  have p10 : (1) * mean1 (minor (sameQ s) 1) 0 + (-s) * mean1 (minor (sameQ s) 1) 1 + (s/3) * mean1 (minor (sameQ s) 1) 2 = arcs (1/3) := (row3 (minor_symm sy 1) (st.minor sy 1) 0).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have p11 : (-s) * mean1 (minor (sameQ s) 1) 0 + (1) * mean1 (minor (sameQ s) 1) 1 + (-1/3) * mean1 (minor (sameQ s) 1) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 1) (st.minor sy 1) 1).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p12 : (s/3) * mean1 (minor (sameQ s) 1) 0 + (-1/3) * mean1 (minor (sameQ s) 1) 1 + (1) * mean1 (minor (sameQ s) 1) 2 = arcs (s) := (row3 (minor_symm sy 1) (st.minor sy 1) 2).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have b13 : mean1 (minor (sameQ s) 1) 2 = ((3) / (8)) * arcs (-(s / 3)) + ((9) / (8)) * arcs (s) := by
    linear_combination (norm := (field_simp; ring)) ((3) / (8)) * p11 + ((9) / (8)) * p12
  have p20 : (1) * mean1 (minor (sameQ s) 2) 0 + (-1/3) * mean1 (minor (sameQ s) 2) 1 + (s/3) * mean1 (minor (sameQ s) 2) 2 = arcs (s) := (row3 (minor_symm sy 2) (st.minor sy 2) 0).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p21 : (-1/3) * mean1 (minor (sameQ s) 2) 0 + (1) * mean1 (minor (sameQ s) 2) 1 + (-s) * mean1 (minor (sameQ s) 2) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 2) (st.minor sy 2) 1).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p22 : (s/3) * mean1 (minor (sameQ s) 2) 0 + (-s) * mean1 (minor (sameQ s) 2) 1 + (1) * mean1 (minor (sameQ s) 2) 2 = arcs (1/3) := (row3 (minor_symm sy 2) (st.minor sy 2) 2).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have b20 : mean1 (minor (sameQ s) 2) 0 = ((9) / (8)) * arcs (s) + ((3) / (8)) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((9) / (8)) * p20 + ((3) / (8)) * p21
  have p30 : (1) * mean1 (minor (sameQ s) 3) 0 + (-1/3) * mean1 (minor (sameQ s) 3) 1 + (-s) * mean1 (minor (sameQ s) 3) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 3) (st.minor sy 3) 0).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p31 : (-1/3) * mean1 (minor (sameQ s) 3) 0 + (1) * mean1 (minor (sameQ s) 3) 1 + (s/3) * mean1 (minor (sameQ s) 3) 2 = arcs (s) := (row3 (minor_symm sy 3) (st.minor sy 3) 1).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p32 : (-s) * mean1 (minor (sameQ s) 3) 0 + (s/3) * mean1 (minor (sameQ s) 3) 1 + (1) * mean1 (minor (sameQ s) 3) 2 = arcs (1/3) := (row3 (minor_symm sy 3) (st.minor sy 3) 2).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have b31 : mean1 (minor (sameQ s) 3) 1 = ((3) / (8)) * arcs (-(s / 3)) + ((9) / (8)) * arcs (s) := by
    linear_combination (norm := (field_simp; ring)) ((3) / (8)) * p30 + ((9) / (8)) * p31
  refine (mass_flow aff st).congr_deriv ?_
  have k : (∑ i, ∑ j, (!![0, 0, 1, -1/3; 0, 0, -1/3, 1; 1, -1/3, 0, 0; -1/3, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j * mean2 (sameQ s) i j) / 2 = (1/2) * mean2 (sameQ s) 0 2 + (-1/6) * mean2 (sameQ s) 0 3 + (-1/6) * mean2 (sameQ s) 1 2 + (1/2) * mean2 (sameQ s) 1 3 + (1/2) * mean2 (sameQ s) 2 0 + (-1/6) * mean2 (sameQ s) 2 1 + (-1/6) * mean2 (sameQ s) 3 0 + (1/2) * mean2 (sameQ s) 3 1 := by
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]; ring
  rw [k]
  linear_combination (norm := (field_simp; ring)) ((-s) / (2*(s - 1)*(s + 1))) * d0 + ((-1) / (2*(s - 1)*(s + 1))) * h02 + ((-s) / (2*(s - 1)*(s + 1))) * d1 + ((-1) / (2*(s - 1)*(s + 1))) * h13 + ((-s) / (2*(s - 1)*(s + 1))) * d2 + ((-1) / (2*(s - 1)*(s + 1))) * h20 + ((-s) / (2*(s - 1)*(s + 1))) * d3 + ((-1) / (2*(s - 1)*(s + 1))) * h31 + ((-1) / (2*(s - 1)*(s + 1))) * b02 + ((-1) / (2*(s - 1)*(s + 1))) * b13 + ((-1) / (2*(s - 1)*(s + 1))) * b20 + ((-1) / (2*(s - 1)*(s + 1))) * b31

/-- Two neighboring faces of the cone for four centers. -/
def nextQ (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1/3, s/3, s/3; -1/3, 1, s/3, -s; s/3, s/3, 1, -1/3; s/3, -s, -1/3, 1]
theorem nextQ_symm (s : ℝ) : (nextQ s).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem nextQ_deriv {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (st : Stout (nextQ s)) : HasDerivAt (fun s => mass (nextQ s)) ((s * (5 - 2 * s ^ 2) * (3 - s ^ 2) * mass (nextQ s) - 9 / 4 * (1 - s ^ 2) * (3 - s ^ 2) * arcs s + 3 / 4 * (9 - s ^ 2) * (1 + s ^ 2) * arcs (-(s / 3)) - 6 * s * arcs (1 / 3)) / ((4 - s ^ 2) * (1 - s ^ 2) * (3 - s ^ 2))) s := by
  have sy := nextQ_symm s
  have aff : ∀ t, nextQ t = nextQ 0 - t • !![0, 0, -1/3, -1/3; 0, 0, -1/3, 1; -1/3, -1/3, 0, 0; -1/3, 1, 0, 0] := fun t => by ext i j; fin_cases i <;> fin_cases j <;> simp [nextQ] <;> ring
  have hc : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hc' : 1 - s ≠ 0 := by linarith [hs.2]
  have hc1 : s - 1 ≠ 0 := by linarith [hs.2]
  have hc2 : s + 1 ≠ 0 := by linarith [hs.1]
  have hT1 : s - 2 ≠ 0 := by linarith [hs.2]
  have hT2 : s + 2 ≠ 0 := by linarith [hs.1]
  have hD : s ^ 2 - 3 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hT : 4 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hD' : 3 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have d0 : (1) * mean2 (nextQ s) 0 0 + (-1/3) * mean2 (nextQ s) 0 1 + (s/3) * mean2 (nextQ s) 0 2 + (s/3) * mean2 (nextQ s) 0 3 = mass (nextQ s) := row4' sy st 0
  have h02 : (1) * mean2 (nextQ s) 2 0 + (-1/3) * mean2 (nextQ s) 2 1 + (s/3) * mean2 (nextQ s) 2 2 + (s/3) * mean2 (nextQ s) 2 3 = mean1 (minor (nextQ s) 0) 1 := row4 sy st 0 1
  have d1 : (-1/3) * mean2 (nextQ s) 1 0 + (1) * mean2 (nextQ s) 1 1 + (s/3) * mean2 (nextQ s) 1 2 + (-s) * mean2 (nextQ s) 1 3 = mass (nextQ s) := row4' sy st 1
  have h10 : (-1/3) * mean2 (nextQ s) 0 0 + (1) * mean2 (nextQ s) 0 1 + (s/3) * mean2 (nextQ s) 0 2 + (-s) * mean2 (nextQ s) 0 3 = mean1 (minor (nextQ s) 1) 0 := row4 sy st 1 0
  have h12 : (-1/3) * mean2 (nextQ s) 2 0 + (1) * mean2 (nextQ s) 2 1 + (s/3) * mean2 (nextQ s) 2 2 + (-s) * mean2 (nextQ s) 2 3 = mean1 (minor (nextQ s) 1) 1 := row4 sy st 1 1
  have h13 : (-1/3) * mean2 (nextQ s) 3 0 + (1) * mean2 (nextQ s) 3 1 + (s/3) * mean2 (nextQ s) 3 2 + (-s) * mean2 (nextQ s) 3 3 = mean1 (minor (nextQ s) 1) 2 := row4 sy st 1 2
  have d2 : (s/3) * mean2 (nextQ s) 2 0 + (s/3) * mean2 (nextQ s) 2 1 + (1) * mean2 (nextQ s) 2 2 + (-1/3) * mean2 (nextQ s) 2 3 = mass (nextQ s) := row4' sy st 2
  have h20 : (s/3) * mean2 (nextQ s) 0 0 + (s/3) * mean2 (nextQ s) 0 1 + (1) * mean2 (nextQ s) 0 2 + (-1/3) * mean2 (nextQ s) 0 3 = mean1 (minor (nextQ s) 2) 0 := row4 sy st 2 0
  have d3 : (s/3) * mean2 (nextQ s) 3 0 + (-s) * mean2 (nextQ s) 3 1 + (-1/3) * mean2 (nextQ s) 3 2 + (1) * mean2 (nextQ s) 3 3 = mass (nextQ s) := row4' sy st 3
  have h30 : (s/3) * mean2 (nextQ s) 0 0 + (-s) * mean2 (nextQ s) 0 1 + (-1/3) * mean2 (nextQ s) 0 2 + (1) * mean2 (nextQ s) 0 3 = mean1 (minor (nextQ s) 3) 0 := row4 sy st 3 0
  have h31 : (s/3) * mean2 (nextQ s) 1 0 + (-s) * mean2 (nextQ s) 1 1 + (-1/3) * mean2 (nextQ s) 1 2 + (1) * mean2 (nextQ s) 1 3 = mean1 (minor (nextQ s) 3) 1 := row4 sy st 3 1
  have h32 : (s/3) * mean2 (nextQ s) 2 0 + (-s) * mean2 (nextQ s) 2 1 + (-1/3) * mean2 (nextQ s) 2 2 + (1) * mean2 (nextQ s) 2 3 = mean1 (minor (nextQ s) 3) 2 := row4 sy st 3 2
  have p00 : (1) * mean1 (minor (nextQ s) 0) 0 + (s/3) * mean1 (minor (nextQ s) 0) 1 + (-s) * mean1 (minor (nextQ s) 0) 2 = arcs (1/3) := (row3 (minor_symm sy 0) (st.minor sy 0) 0).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have p01 : (s/3) * mean1 (minor (nextQ s) 0) 0 + (1) * mean1 (minor (nextQ s) 0) 1 + (-1/3) * mean1 (minor (nextQ s) 0) 2 = arcs (s) := (row3 (minor_symm sy 0) (st.minor sy 0) 1).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p02 : (-s) * mean1 (minor (nextQ s) 0) 0 + (-1/3) * mean1 (minor (nextQ s) 0) 1 + (1) * mean1 (minor (nextQ s) 0) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 0) (st.minor sy 0) 2).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have b02 : mean1 (minor (nextQ s) 0) 1 = ((9) / (8)) * arcs (s) + ((3) / (8)) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((9) / (8)) * p01 + ((3) / (8)) * p02
  have p10 : (1) * mean1 (minor (nextQ s) 1) 0 + (s/3) * mean1 (minor (nextQ s) 1) 1 + (s/3) * mean1 (minor (nextQ s) 1) 2 = arcs (1/3) := (row3 (minor_symm sy 1) (st.minor sy 1) 0).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have p11 : (s/3) * mean1 (minor (nextQ s) 1) 0 + (1) * mean1 (minor (nextQ s) 1) 1 + (-1/3) * mean1 (minor (nextQ s) 1) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 1) (st.minor sy 1) 1).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p12 : (s/3) * mean1 (minor (nextQ s) 1) 0 + (-1/3) * mean1 (minor (nextQ s) 1) 1 + (1) * mean1 (minor (nextQ s) 1) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 1) (st.minor sy 1) 2).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have b10 : mean1 (minor (nextQ s) 1) 0 = ((-3) / (s^2 - 3)) * arcs (1/3) + ((3*s) / (2*(s^2 - 3))) * arcs (-(s / 3)) + ((3*s) / (2*(s^2 - 3))) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((-3) / (s^2 - 3)) * p10 + ((3*s) / (2*(s^2 - 3))) * p11 + ((3*s) / (2*(s^2 - 3))) * p12
  have b12 : mean1 (minor (nextQ s) 1) 1 = ((3*s) / (2*(s^2 - 3))) * arcs (1/3) + ((3*s^2 - 27) / (8*(s^2 - 3))) * arcs (-(s / 3)) + ((-3*s^2 - 9) / (8*(s^2 - 3))) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((3*s) / (2*(s^2 - 3))) * p10 + ((3*s^2 - 27) / (8*(s^2 - 3))) * p11 + ((-3*s^2 - 9) / (8*(s^2 - 3))) * p12
  have b13 : mean1 (minor (nextQ s) 1) 2 = ((3*s) / (2*(s^2 - 3))) * arcs (1/3) + ((-3*s^2 - 9) / (8*(s^2 - 3))) * arcs (-(s / 3)) + ((3*s^2 - 27) / (8*(s^2 - 3))) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((3*s) / (2*(s^2 - 3))) * p10 + ((-3*s^2 - 9) / (8*(s^2 - 3))) * p11 + ((3*s^2 - 27) / (8*(s^2 - 3))) * p12
  have p20 : (1) * mean1 (minor (nextQ s) 2) 0 + (-1/3) * mean1 (minor (nextQ s) 2) 1 + (s/3) * mean1 (minor (nextQ s) 2) 2 = arcs (s) := (row3 (minor_symm sy 2) (st.minor sy 2) 0).trans (mass_pair rfl rfl (show ((-s) : ℝ) = -(s) by ring) (show ((-s) : ℝ) = -(s) by ring))
  have p21 : (-1/3) * mean1 (minor (nextQ s) 2) 0 + (1) * mean1 (minor (nextQ s) 2) 1 + (-s) * mean1 (minor (nextQ s) 2) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 2) (st.minor sy 2) 1).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p22 : (s/3) * mean1 (minor (nextQ s) 2) 0 + (-s) * mean1 (minor (nextQ s) 2) 1 + (1) * mean1 (minor (nextQ s) 2) 2 = arcs (1/3) := (row3 (minor_symm sy 2) (st.minor sy 2) 2).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have b20 : mean1 (minor (nextQ s) 2) 0 = ((9) / (8)) * arcs (s) + ((3) / (8)) * arcs (-(s / 3)) := by
    linear_combination (norm := (field_simp; ring)) ((9) / (8)) * p20 + ((3) / (8)) * p21
  have p30 : (1) * mean1 (minor (nextQ s) 3) 0 + (-1/3) * mean1 (minor (nextQ s) 3) 1 + (s/3) * mean1 (minor (nextQ s) 3) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 3) (st.minor sy 3) 0).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p31 : (-1/3) * mean1 (minor (nextQ s) 3) 0 + (1) * mean1 (minor (nextQ s) 3) 1 + (s/3) * mean1 (minor (nextQ s) 3) 2 = arcs (-(s / 3)) := (row3 (minor_symm sy 3) (st.minor sy 3) 1).trans (mass_pair rfl rfl (show ((s/3) : ℝ) = -(-(s / 3)) by ring) (show ((s/3) : ℝ) = -(-(s / 3)) by ring))
  have p32 : (s/3) * mean1 (minor (nextQ s) 3) 0 + (s/3) * mean1 (minor (nextQ s) 3) 1 + (1) * mean1 (minor (nextQ s) 3) 2 = arcs (1/3) := (row3 (minor_symm sy 3) (st.minor sy 3) 2).trans (mass_pair rfl rfl (show ((-1/3) : ℝ) = -(1/3) by ring) (show ((-1/3) : ℝ) = -(1/3) by ring))
  have b30 : mean1 (minor (nextQ s) 3) 0 = ((3*s^2 - 27) / (8*(s^2 - 3))) * arcs (-(s / 3)) + ((-3*s^2 - 9) / (8*(s^2 - 3))) * arcs (-(s / 3)) + ((3*s) / (2*(s^2 - 3))) * arcs (1/3) := by
    linear_combination (norm := (field_simp; ring)) ((3*s^2 - 27) / (8*(s^2 - 3))) * p30 + ((-3*s^2 - 9) / (8*(s^2 - 3))) * p31 + ((3*s) / (2*(s^2 - 3))) * p32
  have b31 : mean1 (minor (nextQ s) 3) 1 = ((-3*s^2 - 9) / (8*(s^2 - 3))) * arcs (-(s / 3)) + ((3*s^2 - 27) / (8*(s^2 - 3))) * arcs (-(s / 3)) + ((3*s) / (2*(s^2 - 3))) * arcs (1/3) := by
    linear_combination (norm := (field_simp; ring)) ((-3*s^2 - 9) / (8*(s^2 - 3))) * p30 + ((3*s^2 - 27) / (8*(s^2 - 3))) * p31 + ((3*s) / (2*(s^2 - 3))) * p32
  have b32 : mean1 (minor (nextQ s) 3) 2 = ((3*s) / (2*(s^2 - 3))) * arcs (-(s / 3)) + ((3*s) / (2*(s^2 - 3))) * arcs (-(s / 3)) + ((-3) / (s^2 - 3)) * arcs (1/3) := by
    linear_combination (norm := (field_simp; ring)) ((3*s) / (2*(s^2 - 3))) * p30 + ((3*s) / (2*(s^2 - 3))) * p31 + ((-3) / (s^2 - 3)) * p32
  refine (mass_flow aff st).congr_deriv ?_
  have k : (∑ i, ∑ j, (!![0, 0, -1/3, -1/3; 0, 0, -1/3, 1; -1/3, -1/3, 0, 0; -1/3, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) i j * mean2 (nextQ s) i j) / 2 = (-1/6) * mean2 (nextQ s) 0 2 + (-1/6) * mean2 (nextQ s) 0 3 + (-1/6) * mean2 (nextQ s) 1 2 + (1/2) * mean2 (nextQ s) 1 3 + (-1/6) * mean2 (nextQ s) 2 0 + (-1/6) * mean2 (nextQ s) 2 1 + (-1/6) * mean2 (nextQ s) 3 0 + (1/2) * mean2 (nextQ s) 3 1 := by
    simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]; ring
  rw [k]
  linear_combination (norm := (field_simp; ring)) ((-s) / (2*(s - 2)*(s + 2))) * d0 + ((1) / ((s - 2)*(s + 2))) * h02 + ((-s) / (2*(s - 1)*(s + 1))) * d1 + ((-s) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * h10 + ((s^2 - 2) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * h12 + ((-1) / (2*(s - 1)*(s + 1))) * h13 + ((-s) / (2*(s - 2)*(s + 2))) * d2 + ((1) / ((s - 2)*(s + 2))) * h20 + ((-s) / (2*(s - 1)*(s + 1))) * d3 + ((s^2 - 2) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * h30 + ((-1) / (2*(s - 1)*(s + 1))) * h31 + ((-s) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * h32 + ((1) / ((s - 2)*(s + 2))) * b02 + ((-s) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * b10 + ((s^2 - 2) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * b12 + ((-1) / (2*(s - 1)*(s + 1))) * b13 + ((1) / ((s - 2)*(s + 2))) * b20 + ((s^2 - 2) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * b30 + ((-1) / (2*(s - 1)*(s + 1))) * b31 + ((-s) / (2*(s - 2)*(s - 1)*(s + 1)*(s + 2))) * b32
end GaussianCenters
#print axioms GaussianCenters.planeQ_deriv
#print axioms GaussianCenters.sameQ_deriv
#print axioms GaussianCenters.nextQ_deriv
