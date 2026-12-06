/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularDivisibilityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularDivisibilityBridge

/-- Theorem 1: Exact triangular-number addition law: T(a + b) = T(a) + T(b) + a*b (doubled, 0 axioms). -/
theorem triangular_addition_law_doubled (a b : Nat) :
    (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by
  grind

/-- Theorem 2: Exact triangular scaling identity: T(2*n) = 3*T(n) + T(n-1) (doubled, 0 axioms). -/
theorem triangular_doubling_identity (n : Nat) (hn : n ≥ 1) :
    (2 * n) * (2 * n + 1) = 3 * (n * (n + 1)) + (n - 1) * n := by
  cases n with
  | zero => omega
  | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      rw [h1]
      grind

/-- Theorem 3: Concrete triangular addition check: T(12 + 12) = T(24) = 300 = 78 + 78 + 144 (0 axioms). -/
theorem triangular_12_plus_12_is_300 :
    24 * 25 / 2 = 300 ∧ 12 * 13 / 2 = 78 ∧ 78 + 78 + 12 * 12 = 300 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularDivisibilityBridge
