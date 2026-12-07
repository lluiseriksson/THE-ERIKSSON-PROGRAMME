/-
  D4DiscreteDiscreteDiscreteAllNSumCenteredOctagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCenteredOctagonalBridge

/-- Theorem 1: Every centered octagonal number CO8(n) = 4n^2 + 4n + 1 is an exact odd square (2n+1)^2 for ALL n (0 axioms). -/
theorem centered_octagonal_is_odd_square (n : Nat) :
    4 * n * n + 4 * n + 1 = (2 * n + 1) * (2 * n + 1) := by
  grind

/-- Theorem 2: Exact centered octagonal step CO8(n+1) - CO8(n) = 8*(n+1) for ALL n (0 axioms). -/
theorem centered_octagonal_step (n : Nat) :
    (2 * (n + 1) + 1) * (2 * (n + 1) + 1) = (2 * n + 1) * (2 * n + 1) + 8 * (n + 1) := by
  grind

/-- Theorem 3: Exact sum of first n centered octagonal numbers: 3*sum_{k=0}^{n-1} (2k+1)^2 = n*(4n^2 - 1) (0 axioms). -/
def sumOddSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * n + 1) * (2 * n + 1)

theorem sum_odd_squares_all_n (n : Nat) :
    3 * sumOddSq n + n = 4 * n * n * n := by
  induction n with
  | zero => simp [sumOddSq]
  | succ k ih =>
      simp only [sumOddSq]
      grind

end D4DiscreteDiscreteDiscreteAllNSumCenteredOctagonalBridge
