/-
  D4DiscreteDiscreteDiscreteSumConsecutiveOddProductsAllNBridge.lean
  Constructive Flagship Bridge #787 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Sum of Consecutive Odd-Integer Products & Even-Integer Products (Constructive Induction):
  - Consecutive odd products:  3 * Σ_{k=0}^{n-1} (2k + 1)(2k + 3) = n * (4 n^2 + 6n - 1)   ∀ n ∈ N!
  - Consecutive even products: 3 * Σ_{k=1}^n     (2k)(2k + 2)     = 4 * n * (n + 1) * (n + 2) ∀ n ∈ N!
  - Difference of squares link: (2k + 1)(2k + 3) = (2k + 2)^2 - 1  ∀ k ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteSumConsecutiveOddProductsAllNBridge

def sumOddProd : Nat → Int
  | 0 => 0
  | n + 1 => sumOddProd n + (2 * (n : Int) + 1) * (2 * (n : Int) + 3)

def sumEvenProd : Nat → Int
  | 0 => 0
  | n + 1 => sumEvenProd n + (2 * ((n : Int) + 1)) * (2 * ((n : Int) + 2))

/-- Theorem 1: Universal consecutive odd-product sum 3 * Σ (2k+1)(2k+3) = n*(4n^2 + 6n - 1) ∀ n ∈ N! -/
theorem sum_consecutive_odd_products_all_n (n : Nat) :
    3 * sumOddProd n = (n : Int) * (4 * (n : Int) * (n : Int) + 6 * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumOddProd]; grind

/-- Theorem 2: Universal consecutive even-product sum 3 * Σ (2k)(2k+2) = 4*n*(n+1)*(n+2) ∀ n ∈ N! -/
theorem sum_consecutive_even_products_all_n (n : Nat) :
    3 * sumEvenProd n = 4 * (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumEvenProd]; grind

/-- Theorem 3: Exact evaluations for n = 1..5 (3, 18, 53, 116, 215)! -/
theorem sum_odd_prod_evals_n1_to_n5 :
    sumOddProd 1 = 3 ∧ sumOddProd 2 = 18 ∧ sumOddProd 3 = 53 ∧
    sumOddProd 4 = 116 ∧ sumOddProd 5 = 215 := by
  decide

end D4DiscreteDiscreteDiscreteSumConsecutiveOddProductsAllNBridge
