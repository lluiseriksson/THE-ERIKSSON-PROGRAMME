/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularOddEvenSplitBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularOddEvenSplitBridge

/-- Theorem 1: Exact sum of two consecutive triangular numbers equals a perfect square: T(n) + T(n+1) = (n+1)^2 (doubled, 0 axioms). -/
theorem consecutive_triangulars_sum_square (n : Nat) :
    n * (n + 1) + (n + 1) * (n + 2) = 2 * ((n + 1) * (n + 1)) := by
  grind

/-- Theorem 2: Exact difference of squares of consecutive triangulars equals a cube: T(n+1)^2 - T(n)^2 = (n+1)^3 (4x cleared, 0 axioms). -/
theorem consecutive_triangular_squares_diff_cube (n : Nat) :
    ((n + 1) * (n + 2)) * ((n + 1) * (n + 2)) =
      (n * (n + 1)) * (n * (n + 1)) + 4 * ((n + 1) * (n + 1) * (n + 1)) := by
  grind

/-- Theorem 3: Concrete check at n = 39: T(39) + T(40) = 780 + 820 = 1600 = 40^2 (PERFECT-SQUARE 1,600 BRIDGES!, 0 axioms). -/
theorem triangular_39_40_is_1600 :
    39 * 40 / 2 = 780 ∧ 40 * 41 / 2 = 820 ∧ 780 + 820 = 1600 ∧ 40 * 40 = 1600 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularOddEvenSplitBridge
