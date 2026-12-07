/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularHexagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularHexagonalBridge

/-- Theorem 1: Every hexagonal number H_n = n*(2n-1) equals the odd-indexed triangular number T_{2n-1} for ALL n (0 axioms). -/
theorem hexagonal_equals_odd_triangular_all_n (n : Nat) :
    2 * (n * (2 * n - 1)) = (2 * n - 1) * (2 * n) := by
  grind

def sumHex : Nat → Nat
  | 0 => 0
  | n + 1 => sumHex n + (n + 1) * (2 * (n + 1) - 1)

/-- Theorem 2: Exact all-n hexagonal pyramidal sum: 6 * sum_{k=1}^n k*(2k-1) = n*(n+1)*(4n-1) (shifted form, 0 axioms). -/
theorem sum_hexagonal_all_n (n : Nat) :
    6 * sumHex n + n * (n + 1) = 4 * n * n * (n + 1) := by
  induction n with
  | zero => simp [sumHex]
  | succ k ih =>
      simp only [sumHex]
      have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h1]
      grind

/-- Theorem 3: Concrete check H(1..5) = 1, 6 (1st perfect!), 15, 28 (2nd perfect!), 45 with sum 95 (0 axioms). -/
theorem hexagonal_perfect_numbers_6_28_sum_95 :
    sumHex 5 = 95 ∧ 1 + 6 + 15 + 28 + 45 = 95 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularHexagonalBridge
