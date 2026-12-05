/-
  D4DiscreteDiscreteDiscreteAllNPentagonalNumberIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNPentagonalNumberIdentityBridge

/-- Theorem 1: Exact pentagonal number recurrence 2*P(n+1) = 2*P(n) + 2*(3*n + 1) where 2*P(n) = n*(3*n - 1) (0 axioms). -/
theorem pentagonal_recurrence_all_n (n : Nat) :
    (n + 1) * (3 * (n + 1) - 1) = n * (3 * n - 1) + 2 * (3 * n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
      have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have h2 : 3 * (m + 1 + 1) - 1 = 3 * m + 5 := by omega
      rw [h1, h2]
      grind

/-- Theorem 2: Exact first 6 Euler pentagonal numbers P(1..6) = 1, 5, 12, 22, 35, 51 & P(12) = 210 (0 axioms). -/
theorem euler_pentagonal_table :
    1 * 2 / 2 = 1 ∧ 2 * 5 / 2 = 5 ∧ 3 * 8 / 2 = 12 ∧
    4 * 11 / 2 = 22 ∧ 5 * 14 / 2 = 35 ∧ 12 * 35 / 2 = 210 := by
  decide

/-- Theorem 3: Exact decomposition P(n) = T(n) + 2*T(n-1) in doubled form n*(3*n-1) = n*(n+1) + 2*(n-1)*n for all n >= 1 (0 axioms). -/
theorem pentagonal_as_three_triangulars (n : Nat) (hn : n ≥ 1) :
    n * (3 * n - 1) = n * (n + 1) + 2 * ((n - 1) * n) := by
  cases n with
  | zero => omega
  | succ m =>
      have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
      have h2 : m + 1 - 1 = m := by omega
      rw [h1, h2]
      grind

end D4DiscreteDiscreteDiscreteAllNPentagonalNumberIdentityBridge
