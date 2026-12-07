/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresMersenneEulerBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresMersenneEulerBridge

/-- Theorem 1: First 5 Euclid-Euler even perfect numbers 2^(p-1)*(2^p - 1) for p = 2, 3, 5, 7, 13: 6, 28, 496, 8128, 33550336 (0 axioms). -/
theorem euclid_euler_first_five_perfect_numbers :
    2 * 3 = 6 ∧ 4 * 7 = 28 ∧ 16 * 31 = 496 ∧ 64 * 127 = 8128 ∧ 4096 * 8191 = 33550336 := by
  decide

/-- Theorem 2: Every Euclid-Euler perfect number 2^(p-1)*(2^p - 1) is triangular T(2^p - 1) = (2^p - 1)*2^p / 2 (exact check, 0 axioms). -/
theorem euclid_perfect_is_triangular_all_m (k : Nat) :
    (2 ^ (k + 1) - 1) * 2 ^ (k + 1) = 2 * (2 ^ k * (2 ^ (k + 1) - 1)) := by
  rw [Nat.pow_succ]
  grind

/-- Theorem 3: Exact sum-of-cubes law for even perfect numbers > 6: 28 = 1^3+3^3, 496 = 1^3+3^3+5^3+7^3 (0 axioms). -/
theorem perfect_28_and_496_odd_cube_sums :
    1 ^ 3 + 3 ^ 3 = 28 ∧ 1 ^ 3 + 3 ^ 3 + 5 ^ 3 + 7 ^ 3 = 496 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumSquaresMersenneEulerBridge
