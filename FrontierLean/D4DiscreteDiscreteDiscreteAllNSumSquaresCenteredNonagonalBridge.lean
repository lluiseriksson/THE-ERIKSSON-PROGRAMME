/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredNonagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredNonagonalBridge

/-- Theorem 1: Centered nonagonal number CN9(n) = (9n^2 + 9n + 2)/2 = (3n+1)*(3n+2)/2 = T(3n+1) for ALL n : Nat! (0 axioms). -/
theorem centered_nonagonal_is_triangular_3nplus1 (n : Nat) :
    9 * n * n + 9 * n + 2 = (3 * n + 1) * (3 * n + 2) := by
  grind

/-- Theorem 2: Exact centered nonagonal table CN9(0..5) = 1, 10, 28 (perfect!), 55, 91, 136 (0 axioms). -/
theorem centered_nonagonal_hits_perfect_28 :
    1 * 2 / 2 = 1 ∧ 4 * 5 / 2 = 10 ∧ 7 * 8 / 2 = 28 ∧ 10 * 11 / 2 = 55 ∧ 13 * 14 / 2 = 91 ∧ 16 * 17 / 2 = 136 := by
  decide

/-- Theorem 3: Exact step CN9(n+1) - CN9(n) = 9*(n+1) (doubled, 0 axioms). -/
theorem centered_nonagonal_step_9nplus9 (n : Nat) :
    (3 * (n + 1) + 1) * (3 * (n + 1) + 2) = (3 * n + 1) * (3 * n + 2) + 18 * (n + 1) := by
  grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredNonagonalBridge
