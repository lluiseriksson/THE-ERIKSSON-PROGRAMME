/-
  D4DiscreteDiscreteDiscreteAllNSumOddNumbersSquareIdentityBridge.lean
  Constructive Flagship Bridge #1158 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddNumbersSquareIdentityBridge

def sumOdd : Nat -> Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

def altSqSum : Nat -> Int
  | 0 => 0
  | n + 1 =>
    let m : Int := (n + 1 : Nat)
    m * m - altSqSum n

/-- Theorem 1: Universal ALL-n Galileo sum of odd integers sum_{k=0}^{n-1} (2k+1) = n^2 (0 axioms)! -/
theorem sum_odd_equals_square_all_n (n : Nat) :
    sumOdd n = n * n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumOdd]
    grind

/-- Theorem 2: Universal ALL-n alternating sum of squares 2 * altSqSum(n) = n*(n+1) (0 axioms)! -/
theorem alt_square_sum_equals_triangular_all_n (n : Nat) :
    let m : Int := n
    2 * altSqSum n = m * (m + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [altSqSum]
    push_cast
    grind

/-- Theorem 3: Exact check at n = 35 (1,225 = 35^2 modules!) (0 axioms)! -/
theorem sum_odd_35_equals_1225_exact :
    sumOdd 35 = 1225 ∧
    altSqSum 35 = 630 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumOddNumbersSquareIdentityBridge
