import FiveQuad
/-! **Four centers**: the integral over the product of the cone with itself through the products of its faces. Written by a script. -/
open MeasureTheory Set Filter Matrix
open scoped Topology
noncomputable section
namespace GaussianCenters

theorem row6 {Q : Matrix (Fin 6) (Fin 6) ℝ} (sy : Q.IsSymm) (st : Stout Q) (i : Fin 6) (l : Fin 5) :
    Q i 0 * mean2 Q (i.succAbove l) 0 + Q i 1 * mean2 Q (i.succAbove l) 1 + Q i 2 * mean2 Q (i.succAbove l) 2 + Q i 3 * mean2 Q (i.succAbove l) 3 + Q i 4 * mean2 Q (i.succAbove l) 4 + Q i 5 * mean2 Q (i.succAbove l) 5 = mean1 (minor Q i) l :=
  (Fin.sum_univ_six _).symm.trans (parts_two (n := 5) sy st i l)
theorem row6' {Q : Matrix (Fin 6) (Fin 6) ℝ} (sy : Q.IsSymm) (st : Stout Q) (i : Fin 6) :
    Q i 0 * mean2 Q i 0 + Q i 1 * mean2 Q i 1 + Q i 2 * mean2 Q i 2 + Q i 3 * mean2 Q i 3 + Q i 4 * mean2 Q i 4 + Q i 5 * mean2 Q i 5 = mass Q :=
  (Fin.sum_univ_six _).symm.trans (parts_same (n := 5) sy st i)
theorem row5 {Q : Matrix (Fin 5) (Fin 5) ℝ} (sy : Q.IsSymm) (st : Stout Q) (i : Fin 5) :
    Q i 0 * mean1 Q 0 + Q i 1 * mean1 Q 1 + Q i 2 * mean1 Q 2 + Q i 3 * mean1 Q 3 + Q i 4 * mean1 Q 4 = mass (minor Q i) :=
  (Fin.sum_univ_five _).symm.trans (parts_one (n := 4) sy st i)

/-- The form of the product of the cone with itself for four centers. -/
def hexaQ (s : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := !![1, -1/3, -1/3, -s, s/3, s/3; -1/3, 1, -1/3, s/3, -s, s/3; -1/3, -1/3, 1, s/3, s/3, -s; -s, s/3, s/3, 1, -1/3, -1/3; s/3, -s, s/3, -1/3, 1, -1/3; s/3, s/3, -s, -1/3, -1/3, 1]
theorem hexaQ_symm (s : ℝ) : (hexaQ s).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem hexaQ_deriv {s : ℝ} (hs : s ∈ Ioo (-1:ℝ) 1) (st : Stout (hexaQ s)) : HasDerivAt (fun s => mass (hexaQ s)) ((3 * s * mass (hexaQ s) + 9 / 2 * (mass (sameQ s) + mass (nextQ s))) / (1 - s ^ 2)) s := by
  have sy := hexaQ_symm s
  have aff : ∀ t, hexaQ t = hexaQ 0 - t • !![0, 0, 0, 1, -1/3, -1/3; 0, 0, 0, -1/3, 1, -1/3; 0, 0, 0, -1/3, -1/3, 1; 1, -1/3, -1/3, 0, 0, 0; -1/3, 1, -1/3, 0, 0, 0; -1/3, -1/3, 1, 0, 0, 0] := fun t => by ext i j; fin_cases i <;> fin_cases j <;> simp [hexaQ] <;> ring
  have hc : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have h0 : (1) * mean2 (hexaQ s) 3 0 + (-1/3) * mean2 (hexaQ s) 3 1 + (-1/3) * mean2 (hexaQ s) 3 2 + (-s) * mean2 (hexaQ s) 3 3 + (s/3) * mean2 (hexaQ s) 3 4 + (s/3) * mean2 (hexaQ s) 3 5 = mean1 (minor (hexaQ s) 0) 2 := row6 sy st 0 2
  have d0 : (-s) * mean2 (hexaQ s) 3 0 + (s/3) * mean2 (hexaQ s) 3 1 + (s/3) * mean2 (hexaQ s) 3 2 + (1) * mean2 (hexaQ s) 3 3 + (-1/3) * mean2 (hexaQ s) 3 4 + (-1/3) * mean2 (hexaQ s) 3 5 = mass (hexaQ s) := row6' sy st 3
  -- permutation (0, 1, 2, 3)
  have m00 : mass (minor (n := 4) (minor (hexaQ s) 0) 2) = mass (sameQ s) := congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)
  have p00 : (s/3) * mean1 (minor (hexaQ s) 0) 0 + (s/3) * mean1 (minor (hexaQ s) 0) 1 + (1) * mean1 (minor (hexaQ s) 0) 2 + (-1/3) * mean1 (minor (hexaQ s) 0) 3 + (-1/3) * mean1 (minor (hexaQ s) 0) 4 = mass (sameQ s) := (row5 (minor_symm sy 0) (st.minor sy 0) 2).trans m00
  -- permutation (0, 1, 2, 3)
  have m01 : mass (minor (n := 4) (minor (hexaQ s) 0) 3) = mass (nextQ s) := congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)
  have p01 : (-s) * mean1 (minor (hexaQ s) 0) 0 + (s/3) * mean1 (minor (hexaQ s) 0) 1 + (-1/3) * mean1 (minor (hexaQ s) 0) 2 + (1) * mean1 (minor (hexaQ s) 0) 3 + (-1/3) * mean1 (minor (hexaQ s) 0) 4 = mass (nextQ s) := (row5 (minor_symm sy 0) (st.minor sy 0) 3).trans m01
  -- permutation (1, 0, 2, 3)
  have m02 : mass (minor (n := 4) (minor (hexaQ s) 0) 4) = mass (nextQ s) := (congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)).trans (mass_perm (nextQ s) (Equiv.swap (0 : Fin 4) 1))
  have p02 : (s/3) * mean1 (minor (hexaQ s) 0) 0 + (-s) * mean1 (minor (hexaQ s) 0) 1 + (-1/3) * mean1 (minor (hexaQ s) 0) 2 + (-1/3) * mean1 (minor (hexaQ s) 0) 3 + (1) * mean1 (minor (hexaQ s) 0) 4 = mass (nextQ s) := (row5 (minor_symm sy 0) (st.minor sy 0) 4).trans m02
  have h1 : (-1/3) * mean2 (hexaQ s) 4 0 + (1) * mean2 (hexaQ s) 4 1 + (-1/3) * mean2 (hexaQ s) 4 2 + (s/3) * mean2 (hexaQ s) 4 3 + (-s) * mean2 (hexaQ s) 4 4 + (s/3) * mean2 (hexaQ s) 4 5 = mean1 (minor (hexaQ s) 1) 3 := row6 sy st 1 3
  have d1 : (s/3) * mean2 (hexaQ s) 4 0 + (-s) * mean2 (hexaQ s) 4 1 + (s/3) * mean2 (hexaQ s) 4 2 + (-1/3) * mean2 (hexaQ s) 4 3 + (1) * mean2 (hexaQ s) 4 4 + (-1/3) * mean2 (hexaQ s) 4 5 = mass (hexaQ s) := row6' sy st 4
  -- permutation (0, 1, 2, 3)
  have m10 : mass (minor (n := 4) (minor (hexaQ s) 1) 2) = mass (nextQ s) := congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)
  have p10 : (-s) * mean1 (minor (hexaQ s) 1) 0 + (s/3) * mean1 (minor (hexaQ s) 1) 1 + (1) * mean1 (minor (hexaQ s) 1) 2 + (-1/3) * mean1 (minor (hexaQ s) 1) 3 + (-1/3) * mean1 (minor (hexaQ s) 1) 4 = mass (nextQ s) := (row5 (minor_symm sy 1) (st.minor sy 1) 2).trans m10
  -- permutation (0, 1, 2, 3)
  have m11 : mass (minor (n := 4) (minor (hexaQ s) 1) 3) = mass (sameQ s) := congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)
  have p11 : (s/3) * mean1 (minor (hexaQ s) 1) 0 + (s/3) * mean1 (minor (hexaQ s) 1) 1 + (-1/3) * mean1 (minor (hexaQ s) 1) 2 + (1) * mean1 (minor (hexaQ s) 1) 3 + (-1/3) * mean1 (minor (hexaQ s) 1) 4 = mass (sameQ s) := (row5 (minor_symm sy 1) (st.minor sy 1) 3).trans m11
  -- permutation (1, 0, 3, 2)
  have m12 : mass (minor (n := 4) (minor (hexaQ s) 1) 4) = mass (nextQ s) := (congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)).trans (mass_perm (nextQ s) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (2 : Fin 4) 3)))
  have p12 : (s/3) * mean1 (minor (hexaQ s) 1) 0 + (-s) * mean1 (minor (hexaQ s) 1) 1 + (-1/3) * mean1 (minor (hexaQ s) 1) 2 + (-1/3) * mean1 (minor (hexaQ s) 1) 3 + (1) * mean1 (minor (hexaQ s) 1) 4 = mass (nextQ s) := (row5 (minor_symm sy 1) (st.minor sy 1) 4).trans m12
  have h2 : (-1/3) * mean2 (hexaQ s) 5 0 + (-1/3) * mean2 (hexaQ s) 5 1 + (1) * mean2 (hexaQ s) 5 2 + (s/3) * mean2 (hexaQ s) 5 3 + (s/3) * mean2 (hexaQ s) 5 4 + (-s) * mean2 (hexaQ s) 5 5 = mean1 (minor (hexaQ s) 2) 4 := row6 sy st 2 4
  have d2 : (s/3) * mean2 (hexaQ s) 5 0 + (s/3) * mean2 (hexaQ s) 5 1 + (-s) * mean2 (hexaQ s) 5 2 + (-1/3) * mean2 (hexaQ s) 5 3 + (-1/3) * mean2 (hexaQ s) 5 4 + (1) * mean2 (hexaQ s) 5 5 = mass (hexaQ s) := row6' sy st 5
  -- permutation (0, 1, 3, 2)
  have m20 : mass (minor (n := 4) (minor (hexaQ s) 2) 2) = mass (nextQ s) := (congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)).trans (mass_perm (nextQ s) (Equiv.swap (2 : Fin 4) 3))
  have p20 : (-s) * mean1 (minor (hexaQ s) 2) 0 + (s/3) * mean1 (minor (hexaQ s) 2) 1 + (1) * mean1 (minor (hexaQ s) 2) 2 + (-1/3) * mean1 (minor (hexaQ s) 2) 3 + (-1/3) * mean1 (minor (hexaQ s) 2) 4 = mass (nextQ s) := (row5 (minor_symm sy 2) (st.minor sy 2) 2).trans m20
  -- permutation (1, 0, 3, 2)
  have m21 : mass (minor (n := 4) (minor (hexaQ s) 2) 3) = mass (nextQ s) := (congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)).trans (mass_perm (nextQ s) ((Equiv.swap (0 : Fin 4) 1).trans (Equiv.swap (2 : Fin 4) 3)))
  have p21 : (s/3) * mean1 (minor (hexaQ s) 2) 0 + (-s) * mean1 (minor (hexaQ s) 2) 1 + (-1/3) * mean1 (minor (hexaQ s) 2) 2 + (1) * mean1 (minor (hexaQ s) 2) 3 + (-1/3) * mean1 (minor (hexaQ s) 2) 4 = mass (nextQ s) := (row5 (minor_symm sy 2) (st.minor sy 2) 3).trans m21
  -- permutation (0, 1, 2, 3)
  have m22 : mass (minor (n := 4) (minor (hexaQ s) 2) 4) = mass (sameQ s) := congrArg mass (by ext u v; fin_cases u <;> fin_cases v <;> rfl)
  have p22 : (s/3) * mean1 (minor (hexaQ s) 2) 0 + (s/3) * mean1 (minor (hexaQ s) 2) 1 + (-1/3) * mean1 (minor (hexaQ s) 2) 2 + (-1/3) * mean1 (minor (hexaQ s) 2) 3 + (1) * mean1 (minor (hexaQ s) 2) 4 = mass (sameQ s) := (row5 (minor_symm sy 2) (st.minor sy 2) 4).trans m22
  have c00 := mean2_comm (hexaQ s) 0 3
  have c01 := mean2_comm (hexaQ s) 0 4
  have c02 := mean2_comm (hexaQ s) 0 5
  have c10 := mean2_comm (hexaQ s) 1 3
  have c11 := mean2_comm (hexaQ s) 1 4
  have c12 := mean2_comm (hexaQ s) 1 5
  have c20 := mean2_comm (hexaQ s) 2 3
  have c21 := mean2_comm (hexaQ s) 2 4
  have c22 := mean2_comm (hexaQ s) 2 5
  refine (mass_flow aff st).congr_deriv ?_
  have k : (∑ i, ∑ j, (!![0, 0, 0, 1, -1/3, -1/3; 0, 0, 0, -1/3, 1, -1/3; 0, 0, 0, -1/3, -1/3, 1; 1, -1/3, -1/3, 0, 0, 0; -1/3, 1, -1/3, 0, 0, 0; -1/3, -1/3, 1, 0, 0, 0] : Matrix (Fin 6) (Fin 6) ℝ) i j * mean2 (hexaQ s) i j) / 2 = (1/2) * mean2 (hexaQ s) 0 3 + (-1/6) * mean2 (hexaQ s) 0 4 + (-1/6) * mean2 (hexaQ s) 0 5 + (-1/6) * mean2 (hexaQ s) 1 3 + (1/2) * mean2 (hexaQ s) 1 4 + (-1/6) * mean2 (hexaQ s) 1 5 + (-1/6) * mean2 (hexaQ s) 2 3 + (-1/6) * mean2 (hexaQ s) 2 4 + (1/2) * mean2 (hexaQ s) 2 5 + (1/2) * mean2 (hexaQ s) 3 0 + (-1/6) * mean2 (hexaQ s) 3 1 + (-1/6) * mean2 (hexaQ s) 3 2 + (-1/6) * mean2 (hexaQ s) 4 0 + (1/2) * mean2 (hexaQ s) 4 1 + (-1/6) * mean2 (hexaQ s) 4 2 + (-1/6) * mean2 (hexaQ s) 5 0 + (-1/6) * mean2 (hexaQ s) 5 1 + (1/2) * mean2 (hexaQ s) 5 2 := by
    simp only [Fin.sum_univ_six, Matrix.of_apply, Matrix.cons_val]; ring
  rw [k]
  linear_combination (norm := (field_simp; ring)) 1 / (1 - s ^ 2) * h0 + s / (1 - s ^ 2) * d0 + 3/2 / (1 - s ^ 2) * p00 + 3/4 / (1 - s ^ 2) * p01 + 3/4 / (1 - s ^ 2) * p02 + 1 / (1 - s ^ 2) * h1 + s / (1 - s ^ 2) * d1 + 3/4 / (1 - s ^ 2) * p10 + 3/2 / (1 - s ^ 2) * p11 + 3/4 / (1 - s ^ 2) * p12 + 1 / (1 - s ^ 2) * h2 + s / (1 - s ^ 2) * d2 + 3/4 / (1 - s ^ 2) * p20 + 3/4 / (1 - s ^ 2) * p21 + 3/2 / (1 - s ^ 2) * p22 + (1/2) * c00 + (-1/6) * c01 + (-1/6) * c02 + (-1/6) * c10 + (1/2) * c11 + (-1/6) * c12 + (-1/6) * c20 + (-1/6) * c21 + (1/2) * c22
end GaussianCenters
#print axioms GaussianCenters.hexaQ_deriv
