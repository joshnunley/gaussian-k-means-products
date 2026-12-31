import FiveMix
/-! **The first coefficients** by types of words. -/
noncomputable section
namespace GaussianCenters
variable {r : ℕ} (H : ℕ → List ℕ → ℝ)

theorem tour_one : tour r H 1 0 [] = H 1 [] + r * H 0 [1] := by
  simp [tour, place]
theorem tour_two : tour r H 2 0 [] = H 2 [] + 2 * r * H 1 [1] + r * H 0 [2] + r * (r - 1) * H 0 [1, 1] := by
  simp [tour, place]; ring
theorem tour_three : tour r H 3 0 [] = H 3 [] + 3 * r * H 2 [1] + 3 * r * H 1 [2] + 3 * r * (r - 1) * H 1 [1, 1] + r * H 0 [3] + 3 * r * (r - 1) * H 0 [2, 1] + r * (r - 1) * (r - 2) * H 0 [1, 1, 1] := by
  simp [tour, place]; ring
theorem tour_four : tour r H 4 0 [] = H 4 [] + 4 * r * H 3 [1] + 6 * r * H 2 [2] + 6 * r * (r - 1) * H 2 [1, 1] + 4 * r * H 1 [3] + 12 * r * (r - 1) * H 1 [2, 1] + 4 * r * (r - 1) * (r - 2) * H 1 [1, 1, 1]
    + r * H 0 [4] + 4 * r * (r - 1) * H 0 [3, 1] + 3 * r * (r - 1) * H 0 [2, 2] + 6 * r * (r - 1) * (r - 2) * H 0 [2, 1, 1] + r * (r - 1) * (r - 2) * (r - 3) * H 0 [1, 1, 1, 1] := by
  simp [tour, place]; ring
theorem tour_five : tour r H 5 0 [] = H 5 [] + 5 * r * H 4 [1] + 10 * r * H 3 [2] + 10 * r * (r - 1) * H 3 [1, 1] + 10 * r * H 2 [3] + 30 * r * (r - 1) * H 2 [2, 1] + 10 * r * (r - 1) * (r - 2) * H 2 [1, 1, 1]
    + 5 * r * H 1 [4] + 20 * r * (r - 1) * H 1 [3, 1] + 15 * r * (r - 1) * H 1 [2, 2] + 30 * r * (r - 1) * (r - 2) * H 1 [2, 1, 1] + 5 * r * (r - 1) * (r - 2) * (r - 3) * H 1 [1, 1, 1, 1]
    + r * H 0 [5] + 5 * r * (r - 1) * H 0 [4, 1] + 10 * r * (r - 1) * H 0 [3, 2] + 10 * r * (r - 1) * (r - 2) * H 0 [3, 1, 1] + 15 * r * (r - 1) * (r - 2) * H 0 [2, 2, 1]
    + 10 * r * (r - 1) * (r - 2) * (r - 3) * H 0 [2, 1, 1, 1] + r * (r - 1) * (r - 2) * (r - 3) * (r - 4) * H 0 [1, 1, 1, 1, 1] := by
  simp [tour, place]; ring
end GaussianCenters
#print axioms GaussianCenters.tour_five
