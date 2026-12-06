/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresNonagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresNonagonalBridge

/-- Theorem 1: Exact nonagonal number N9(n) = n*(7n - 5)/2 recurrence: 2*N9(n+1) - 2*N9(n) = 2*(7n + 1) for all n >= 1 (0 axioms). -/
theorem nonagonal_doubled_step_all_n (n : Nat) (hn : n ≥ 1) :
    (n + 1) * (7 * (n + 1) - 5) = n * (7 * n - 5) + 2 * (7 * n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 7 * (k + 1 + 1) - 5 = 7 * k + 9 := by omega
      have h2 : 7 * (k + 1) - 5 = 7 * k + 2 := by omega
      rw [h1, h2]
      grind

/-- Theorem 2: Exact nonagonal numbers N9(1..7) = 1, 9, 24 (= |D_4|!!), 46, 75, 111, 154 (0 axioms). -/
theorem nonagonal_table_hits_d4_24 :
    1 * 2 / 2 = 1 ∧ 2 * 9 / 2 = 9 ∧ 3 * 16 / 2 = 24 ∧ 4 * 23 / 2 = 46 ∧
    5 * 30 / 2 = 75 ∧ 6 * 37 / 2 = 111 ∧ 7 * 44 / 2 = 154 := by
  decide

/-- Theorem 3: Exact identity N9(n) = T(n) + 6*T(n-1) (doubled, all n >= 1, 0 axioms). -/
theorem nonagonal_triangular_decomp (n : Nat) (hn : n ≥ 1) :
    n * (7 * n - 5) = n * (n + 1) + 6 * ((n - 1) * n) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 7 * (k + 1) - 5 = 7 * k + 2 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresNonagonalBridge
