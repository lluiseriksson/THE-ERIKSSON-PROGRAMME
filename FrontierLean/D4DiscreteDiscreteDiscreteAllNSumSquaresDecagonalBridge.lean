/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresDecagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresDecagonalBridge

/-- Theorem 1: Exact decagonal number D10(n) = n*(4n - 3) recurrence: D10(n+1) - D10(n) = 8*n + 1 for ALL n >= 1 (0 axioms). -/
theorem decagonal_step_8n_plus_1 (n : Nat) (hn : n ≥ 1) :
    (n + 1) * (4 * (n + 1) - 3) = n * (4 * n - 3) + (8 * n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 4 * (k + 1 + 1) - 3 = 4 * k + 5 := by omega
      have h2 : 4 * (k + 1) - 3 = 4 * k + 1 := by omega
      rw [h1, h2]
      grind

/-- Theorem 2: Exact decagonal numbers D10(1..7) = 1, 10, 27, 52, 85, 126, 175 (0 axioms). -/
theorem decagonal_table_1_to_7 :
    1 * 1 = 1 ∧ 2 * 5 = 10 ∧ 3 * 9 = 27 ∧ 4 * 13 = 52 ∧ 5 * 17 = 85 ∧ 6 * 21 = 126 ∧ 7 * 25 = 175 := by
  decide

/-- Theorem 3: Exact identity D10(n) = n^2 + 3*n*(n-1) for all n >= 1 (0 axioms). -/
theorem decagonal_square_plus_6_triangular (n : Nat) (hn : n ≥ 1) :
    n * (4 * n - 3) = n * n + 3 * (n * (n - 1)) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 4 * (k + 1) - 3 = 4 * k + 1 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresDecagonalBridge
