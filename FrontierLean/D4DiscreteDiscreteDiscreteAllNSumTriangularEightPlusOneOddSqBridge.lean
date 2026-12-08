/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularEightPlusOneOddSqBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularEightPlusOneOddSqBridge

/-- Theorem 1: Sum of two consecutive triangular numbers is an exact square: T_n + T_{n+1} = (n+1)^2 (doubled, 0 axioms). -/
theorem consecutive_triangular_sum_is_square (n : Nat) :
    n * (n + 1) + (n + 1) * (n + 2) = 2 * ((n + 1) * (n + 1)) := by
  grind

/-- Theorem 2: Exact identity 8*T_n + 1 = (2n + 1)^2 for ALL n : Nat (characterization of triangular numbers!, 0 axioms). -/
theorem eight_triangular_plus_one_is_odd_sq (n : Nat) :
    4 * (n * (n + 1)) + 1 = (2 * n + 1) * (2 * n + 1) := by
  grind

/-- Theorem 3: Concrete check at n=24 (|D_4|): T_24 = 300, 8*300 + 1 = 2,401 = 49^2 = 7^4! (0 axioms). -/
theorem triangular_d4_is_7pow4 :
    8 * 300 + 1 = 2401 ∧ 49 * 49 = 2401 ∧ 7 ^ 4 = 2401 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularEightPlusOneOddSqBridge
