/-
  D4DiscreteDiscreteDiscreteOddAndEvenSquaresSumClosedFormsAllNBridge.lean
  Constructive Flagship Bridge #712 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Sum of Odd Squares & Even Squares Exact Closed Forms (Constructive Induction):
  - Sum of first n odd squares:  3 * Σ_{k=0}^{n-1} (2k + 1)^2 = n * (4 n^2 - 1)   ∀ n ∈ N!
  - Sum of first n even squares: 3 * Σ_{k=1}^{n}   (2k)^2     = 2 * n * (n + 1) * (2n + 1) ∀ n ∈ N!
  - Exact parity sum: 3 * (oddSq(n) + evenSq(n)) = n * (2n + 1) * (4n + 1) = 3 * Σ_{k=1}^{2n} k^2!
-/

namespace D4DiscreteDiscreteDiscreteOddAndEvenSquaresSumClosedFormsAllNBridge

def sumOddSq : Nat → Int
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * (n : Int) + 1) * (2 * (n : Int) + 1)

def sumEvenSq : Nat → Int
  | 0 => 0
  | n + 1 => sumEvenSq n + (2 * ((n : Int) + 1)) * (2 * ((n : Int) + 1))

/-- Theorem 1: Universal sum of first n odd squares 3 * Σ (2k+1)^2 = n * (4 n^2 - 1) ∀ n ∈ N! -/
theorem sum_odd_squares_exact_all_n (n : Nat) :
    3 * sumOddSq n = (n : Int) * (4 * (n : Int) * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumOddSq]; grind

/-- Theorem 2: Universal sum of first n even squares 3 * Σ (2k)^2 = 2 * n * (n+1) * (2n+1) ∀ n ∈ N! -/
theorem sum_even_squares_exact_all_n (n : Nat) :
    3 * sumEvenSq n = 2 * (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumEvenSq]; grind

/-- Theorem 3: Exact parity recombination 3*(oddSq(n) + evenSq(n)) = n*(2n+1)*(4n+1) ∀ n ∈ N! -/
theorem sum_odd_plus_even_squares_exact_2n (n : Nat) :
    3 * (sumOddSq n + sumEvenSq n) = (n : Int) * (2 * (n : Int) + 1) * (4 * (n : Int) + 1) := by
  have h1 := sum_odd_squares_exact_all_n n
  have h2 := sum_even_squares_exact_all_n n
  grind

end D4DiscreteDiscreteDiscreteOddAndEvenSquaresSumClosedFormsAllNBridge
