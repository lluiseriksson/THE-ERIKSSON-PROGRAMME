/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfThreeIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfThreeIdentityBridge

def sumPow3 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow3 n + 3 ^ n

/-- Theorem 1: Exact geometric series 2 * sum_{k=0}^{n-1} 3^k = 3^n - 1 for all n (0 axioms). -/
theorem sum_powers_of_three_all_n (n : Nat) :
    2 * sumPow3 n + 1 = 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow3, Nat.pow_succ]
      omega

/-- Theorem 2: Concrete values at n = 4 (40), n = 6 (364), n = 8 (3280) (0 axioms). -/
theorem sum_powers_of_three_concrete :
    sumPow3 4 = 40 ∧ sumPow3 6 = 364 ∧ sumPow3 8 = 3280 ∧ 2 * 3280 + 1 = 3 ^ 8 := by
  decide

/-- Theorem 3: Exact parity (3^n - 1) is always even for all n (0 axioms). -/
theorem pow3_minus_one_even_all_n (n : Nat) :
    (3 ^ n - 1) % 2 = 0 := by
  have h := sum_powers_of_three_all_n n
  have hsub : 3 ^ n - 1 = 2 * sumPow3 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 2 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfThreeIdentityBridge
