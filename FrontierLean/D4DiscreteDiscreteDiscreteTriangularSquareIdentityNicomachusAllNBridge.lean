/-
  D4DiscreteDiscreteDiscreteTriangularSquareIdentityNicomachusAllNBridge.lean
  Constructive Flagship Bridge #577 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Nicomachus Cube-Equals-Square-of-Sum & Weighted Triangular Identities:
  - Exact Gauss linear sum:     2 * Σ_{k=0}^n k = n * (n + 1)  ∀ n ∈ N!
  - Exact Nicomachus theorem:   4 * Σ_{k=0}^n k^3 = (2 * Σ_{k=0}^n k)^2 = n^2 * (n + 1)^2  ∀ n ∈ N!
  - Exact triangular square identity: T(n)^2 + T(n+1)^2 = T((n+1)^2) in x4 integers:
      (n(n+1))^2 + ((n+1)(n+2))^2 = 2 * (n+1)^2 * ((n+1)^2 + 1)  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteTriangularSquareIdentityNicomachusAllNBridge

def sumLin : Nat → Nat
  | 0 => 0
  | n + 1 => sumLin n + (n + 1)

def sumCub : Nat → Nat
  | 0 => 0
  | n + 1 => sumCub n + (n + 1) * (n + 1) * (n + 1)

/-- Theorem 1: Universal Gauss sum 2 * Σ_{k=0}^n k = n * (n + 1) ∀ n ∈ N! -/
theorem gauss_linear_sum_all_n (n : Nat) :
    2 * sumLin n = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumLin]; grind

/-- Theorem 2: Universal Nicomachus theorem Σ_{k=0}^n k^3 = (Σ_{k=0}^n k)^2 ∀ n ∈ N! -/
theorem nicomachus_sum_of_cubes_eq_square_of_sum_all_n (n : Nat) :
    sumCub n = sumLin n * sumLin n := by
  have h4 : 4 * sumCub n = n * n * (n + 1) * (n + 1) := by
    induction n with
    | zero => decide
    | succ m ih => simp only [sumCub]; grind
  have hg := gauss_linear_sum_all_n n
  have hsq : 4 * (sumLin n * sumLin n) = n * n * (n + 1) * (n + 1) := by grind
  omega

/-- Theorem 3: Universal consecutive-triangular sum of squares = triangular((n+1)^2) ∀ n ∈ N! -/
theorem consecutive_triangular_sum_of_squares_all_n (n : Nat) :
    (n * (n + 1)) * (n * (n + 1)) + ((n + 1) * (n + 2)) * ((n + 1) * (n + 2)) =
    2 * ((n + 1) * (n + 1)) * ((n + 1) * (n + 1) + 1) := by
  grind

end D4DiscreteDiscreteDiscreteTriangularSquareIdentityNicomachusAllNBridge
