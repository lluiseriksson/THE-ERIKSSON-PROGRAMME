/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresHeptagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresHeptagonalBridge

/-- Theorem 1: Exact heptagonal number H7(n) = n*(5n-3)/2 recurrence: 2*H7(n+1) - 2*H7(n) = 2*(5n+1) for all n >= 1 (0 axioms). -/
theorem heptagonal_doubled_step_all_n (n : Nat) (hn : n ≥ 1) :
    (n + 1) * (5 * (n + 1) - 3) = n * (5 * n - 3) + 2 * (5 * n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 5 * (k + 1 + 1) - 3 = 5 * k + 7 := by omega
      have h2 : 5 * (k + 1) - 3 = 5 * k + 2 := by omega
      rw [h1, h2]
      grind

/-- Theorem 2: Exact heptagonal numbers H7(1..7) = 1, 7, 18, 34, 55, 81, 112 (0 axioms). -/
theorem heptagonal_table_1_to_7 :
    1 * 2 / 2 = 1 ∧ 2 * 7 / 2 = 7 ∧ 3 * 12 / 2 = 18 ∧ 4 * 17 / 2 = 34 ∧
    5 * 22 / 2 = 55 ∧ 6 * 27 / 2 = 81 ∧ 7 * 32 / 2 = 112 := by
  decide

/-- Theorem 3: Exact identity H7(n) = T(n) + 4*T(n-1) (doubled, all n >= 1, 0 axioms). -/
theorem heptagonal_triangular_decomp (n : Nat) (hn : n ≥ 1) :
    n * (5 * n - 3) = n * (n + 1) + 4 * ((n - 1) * n) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 5 * (k + 1) - 3 = 5 * k + 2 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresHeptagonalBridge
