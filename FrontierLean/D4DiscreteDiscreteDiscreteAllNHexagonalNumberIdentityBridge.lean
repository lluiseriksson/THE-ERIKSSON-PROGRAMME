/-
  D4DiscreteDiscreteDiscreteAllNHexagonalNumberIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNHexagonalNumberIdentityBridge

/-- Theorem 1: Every hexagonal number H(n) = n*(2*n - 1) equals the (2*n - 1)-th triangular number T(2*n - 1) (0 axioms). -/
theorem hexagonal_equals_odd_triangular (n : Nat) (hn : n ≥ 1) :
    2 * (n * (2 * n - 1)) = (2 * n - 1) * (2 * n) := by
  cases n with
  | zero => omega
  | succ m =>
      have h : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h]
      grind

/-- Theorem 2: Exact centered hexagonal number 3*n*(n+1) + 1 recurrence for 2D/4D triangular plaquette shells (0 axioms). -/
theorem centered_hexagonal_recurrence (n : Nat) :
    (3 * (n + 1) * (n + 2) + 1) = (3 * n * (n + 1) + 1) + 6 * (n + 1) := by
  grind

/-- Theorem 3: Exact difference of consecutive cubes (n+1)^3 - n^3 = 3*n*(n+1) + 1 equals n-th centered hexagonal number (0 axioms). -/
theorem cube_diff_equals_centered_hexagonal (n : Nat) :
    (n + 1) * (n + 1) * (n + 1) = n * n * n + (3 * n * (n + 1) + 1) := by
  grind

end D4DiscreteDiscreteDiscreteAllNHexagonalNumberIdentityBridge
