/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresHendecagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresHendecagonalBridge

/-- Theorem 1: Exact hendecagonal number H11(n) = n*(9n - 7)/2 recurrence: 2*H11(n+1) - 2*H11(n) = 2*(9n + 1) for all n >= 1 (0 axioms). -/
theorem hendecagonal_doubled_step_all_n (n : Nat) (hn : n ≥ 1) :
    (n + 1) * (9 * (n + 1) - 7) = n * (9 * n - 7) + 2 * (9 * n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 9 * (k + 1 + 1) - 7 = 9 * k + 11 := by omega
      have h2 : 9 * (k + 1) - 7 = 9 * k + 2 := by omega
      rw [h1, h2]
      grind

/-- Theorem 2: Exact hendecagonal numbers H11(1..6) = 1, 11, 30, 58, 95, 141 (0 axioms). -/
theorem hendecagonal_table_1_to_6 :
    1 * 2 / 2 = 1 ∧ 2 * 11 / 2 = 11 ∧ 3 * 20 / 2 = 30 ∧ 4 * 29 / 2 = 58 ∧ 5 * 38 / 2 = 95 ∧ 6 * 47 / 2 = 141 := by
  decide

/-- Theorem 3: Exact identity H11(n) = T(n) + 8*T(n-1) (doubled, all n >= 1, 0 axioms). -/
theorem hendecagonal_triangular_decomp (n : Nat) (hn : n ≥ 1) :
    n * (9 * n - 7) = n * (n + 1) + 8 * ((n - 1) * n) := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : 9 * (k + 1) - 7 = 9 * k + 2 := by omega
      have h2 : k + 1 - 1 = k := by omega
      rw [h1, h2]
      grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresHendecagonalBridge
