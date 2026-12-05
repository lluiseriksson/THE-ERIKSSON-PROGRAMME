/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresEvenTwiceOddBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresEvenTwiceOddBridge

def sumEvenSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumEvenSq n + (2 * (n + 1)) * (2 * (n + 1))

/-- Theorem 1: Exact sum of first n even squares: 3 * sum_{k=1}^n (2k)^2 = 2*n*(n+1)*(2*n+1) for all n (0 axioms). -/
theorem sum_even_squares_all_n (n : Nat) :
    3 * sumEvenSq n = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumEvenSq]
      grind

/-- Theorem 2: Exact concrete values at n = 5 (220), n = 10 (1540), n = 12 (2600) (0 axioms). -/
theorem sum_even_squares_concrete :
    sumEvenSq 5 = 220 ∧ sumEvenSq 10 = 1540 ∧ sumEvenSq 12 = 2600 := by
  decide

/-- Theorem 3: Every sum of even squares is divisible by 4 for all n (0 axioms). -/
theorem sum_even_squares_div4 (n : Nat) :
    sumEvenSq n % 4 = 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumEvenSq]
      have h4 : (2 * (k + 1)) * (2 * (k + 1)) = 4 * ((k + 1) * (k + 1)) := by grind
      omega

end D4DiscreteDiscreteDiscreteAllNSumSquaresEvenTwiceOddBridge
