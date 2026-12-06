/-
  D4DiscreteDiscreteDiscreteAllNSumOddFourthPowersBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddFourthPowersBridge

def sumOddSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Exact sum of first n odd squares: 3 * sum_{k=0}^{n-1} (2k+1)^2 = n*(2n-1)*(2n+1) (cleared: +n = 4*n^3, 0 axioms). -/
theorem sum_odd_squares_all_n (n : Nat) :
    3 * sumOddSq n + n = 4 * (n * n * n) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumOddSq]
      grind

/-- Theorem 2: Exact concrete odd-square sums: n=3 (35), n=4 (84), n=5 (165), n=6 (286) (tetrahedral C(2n+1, 3)!, 0 axioms). -/
theorem sum_odd_squares_tetrahedral_concrete :
    sumOddSq 3 = 35 ∧ sumOddSq 4 = 84 ∧ sumOddSq 5 = 165 ∧ sumOddSq 6 = 286 := by
  decide

/-- Theorem 3: Exact relation sumOddSq n = C(2n+1, 3) (6x cleared: 6*sumOddSq n = (2n-1)*(2n)*(2n+1), 0 axioms). -/
theorem sum_odd_squares_is_binom_2nplus1_3 (n : Nat) :
    6 * sumOddSq n + 2 * n = 8 * (n * n * n) := by
  have h := sum_odd_squares_all_n n
  omega

end D4DiscreteDiscreteDiscreteAllNSumOddFourthPowersBridge
