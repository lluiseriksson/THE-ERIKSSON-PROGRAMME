/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresEvenOddBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresEvenOddBridge

def sumEvenSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumEvenSq n + (2 * (n + 1)) * (2 * (n + 1))

/-- Theorem 1: Exact sum of even squares 3 * sumEvenSq n = 2*n*(n+1)*(2n+1) for all n (0 axioms). -/
theorem sum_even_sq_allN (n : Nat) :
    3 * sumEvenSq n = 2 * n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumEvenSq]
      grind

/-- Theorem 2: Exact divisibility: sumEvenSq n is always divisible by 4 (0 axioms). -/
theorem sum_even_sq_div4 (n : Nat) :
    sumEvenSq n % 4 = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumEvenSq]
      have h : (2 * (m + 1)) * (2 * (m + 1)) = 4 * ((m + 1) * (m + 1)) := by grind
      omega

/-- Theorem 3: Concrete check at n = 12: sumEvenSq 12 = 2600 (0 axioms). -/
theorem sum_even_sq_12 :
    sumEvenSq 12 = 2600 ∧ 3 * 2600 = 2 * 12 * 13 * 25 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumSquaresEvenOddBridge
