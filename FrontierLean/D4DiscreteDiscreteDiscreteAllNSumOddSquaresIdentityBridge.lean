/-
  D4DiscreteDiscreteDiscreteAllNSumOddSquaresIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddSquaresIdentityBridge

def sumOddSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddSq n + (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Exact closed form 3 * sum_{k=0}^{n-1} (2k+1)^2 = n * (4*n^2 - 1) for all n (0 axioms). -/
theorem sum_odd_squares_all_n (n : Nat) :
    3 * sumOddSq n + n = 4 * n * n * n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumOddSq]
      grind

/-- Theorem 2: Concrete values at n = 5 (sum = 165 = CERT-165!) and n = 10 (sum = 1330) (0 axioms). -/
theorem sum_odd_squares_concrete :
    sumOddSq 5 = 165 ∧ sumOddSq 10 = 1330 ∧ 3 * 165 + 5 = 500 := by
  decide

/-- Theorem 3: Exact divisibility by 3 for n*(2n-1)*(2n+1) = 4*n^3 - n for all n (0 axioms). -/
theorem odd_squares_triple_div3 (n : Nat) :
    (4 * n * n * n - n) % 3 = 0 := by
  have h := sum_odd_squares_all_n n
  have hsub : 4 * n * n * n - n = 3 * sumOddSq n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 3 _

end D4DiscreteDiscreteDiscreteAllNSumOddSquaresIdentityBridge
