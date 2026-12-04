/-
  D4DiscreteDiscreteDiscreteSumOfSquaredTriangularNumbersAllNBridge.lean
  Constructive Flagship Bridge #774 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Sum of Squared Triangular Numbers (Constructive Induction):
  With 2 T_k = k(k+1), so 4 T_k^2 = k^2 (k+1)^2:
  - Universal closed form: 15 * Σ_{k=1}^n (k*(k+1))^2 = n * (n+1) * (n+2) * (3 n^2 + 6n + 1)  ∀ n ∈ N!
  - Exact link to Nicomachus & Faulhaber: (k(k+1))^2 = k^4 + 2 k^3 + k^2!
-/

namespace D4DiscreteDiscreteDiscreteSumOfSquaredTriangularNumbersAllNBridge

def sumTriSq4 : Nat → Int
  | 0 => 0
  | n + 1 => sumTriSq4 n + ((n : Int) + 1) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 2)

/-- Theorem 1: UNIVERSAL ALL-n SUM OF SQUARED TRIANGULARS 15 * Σ (k(k+1))^2 = n(n+1)(n+2)(3n^2+6n+1)! -/
theorem sum_squared_triangular_all_n (n : Nat) :
    15 * sumTriSq4 n =
    (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) * (n : Int) + 6 * (n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumTriSq4]; grind

/-- Theorem 2: Exact divisibility by 4 and evaluations for n = 1..5 (T_k^2 sums: 1, 10, 46, 146, 371)! -/
theorem sum_squared_triangular_evals_n1_to_n5 :
    sumTriSq4 1 = 4 * 1 ∧ sumTriSq4 2 = 4 * 10 ∧ sumTriSq4 3 = 4 * 46 ∧
    sumTriSq4 4 = 4 * 146 ∧ sumTriSq4 5 = 4 * 371 := by
  decide

/-- Theorem 3: Exact identity (k*(k+1))^2 = k^4 + 2*k^3 + k^2 for ALL k ∈ Z! -/
theorem triangular_double_square_expansion (k : Int) :
    (k * (k + 1)) * (k * (k + 1)) = k ^ 4 + 2 * k ^ 3 + k ^ 2 := by
  grind

end D4DiscreteDiscreteDiscreteSumOfSquaredTriangularNumbersAllNBridge
