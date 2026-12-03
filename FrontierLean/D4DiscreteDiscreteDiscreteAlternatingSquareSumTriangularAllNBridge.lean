/-
  D4DiscreteDiscreteDiscreteAlternatingSquareSumTriangularAllNBridge.lean
  Constructive Flagship Bridge #705 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Alternating Sum of Squares = Triangular Number (Constructive Induction):
  - Define altSq(0) = 0, altSq(n+1) = (n+1)^2 - altSq(n) = Σ_{k=1}^{n+1} (-1)^{n+1-k} k^2.
  - Universal theorem: 2 * altSq(n) = n * (n + 1)  ∀ n ∈ N!
  - Universal paired-difference identity: altSq(n + 2) - altSq(n) = 2 * n + 3 ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteAlternatingSquareSumTriangularAllNBridge

def altSq : Nat → Int
  | 0 => 0
  | n + 1 => ((n + 1 : Int) * (n + 1 : Int)) - altSq n

/-- Theorem 1: UNIVERSAL ALL-n ALTERNATING SUM OF SQUARES 2 * altSq(n) = n * (n + 1)! -/
theorem alternating_square_sum_eq_triangular_all_n (n : Nat) :
    2 * altSq n = (n : Int) * ((n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [altSq]
    grind

/-- Theorem 2: Universal non-negativity 0 ≤ altSq(n) ∀ n ∈ N! -/
theorem alternating_square_sum_nonneg_all_n (n : Nat) :
    0 ≤ altSq n := by
  have h := alternating_square_sum_eq_triangular_all_n n
  have hprod : (0 : Int) ≤ (n : Int) * ((n : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 3: Universal 2-step odd progression altSq(n + 2) - altSq(n) = 2n + 3 ∀ n ∈ N! -/
theorem alternating_square_sum_two_step_odd (n : Nat) :
    altSq (n + 2) - altSq n = 2 * (n : Int) + 3 := by
  have h1 := alternating_square_sum_eq_triangular_all_n (n + 2)
  have h0 := alternating_square_sum_eq_triangular_all_n n
  grind

end D4DiscreteDiscreteDiscreteAlternatingSquareSumTriangularAllNBridge
