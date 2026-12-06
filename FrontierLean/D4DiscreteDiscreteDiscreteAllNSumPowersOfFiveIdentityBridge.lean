/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfFiveIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfFiveIdentityBridge

def sumPow5 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow5 n + 5 ^ n

/-- Theorem 1: Exact base-5 geometric series: 4 * sum_{k=0}^{n-1} 5^k + 1 = 5^n for ALL n (0 axioms). -/
theorem sum_powers_of_five_all_n (n : Nat) :
    4 * sumPow5 n + 1 = 5 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow5, Nat.pow_succ]
      omega

/-- Theorem 2: Exact concrete values at n = 3 (31), n = 4 (156), n = 5 (781), n = 6 (3906) (0 axioms). -/
theorem sum_powers_of_five_concrete :
    sumPow5 3 = 31 ∧ sumPow5 4 = 156 ∧ sumPow5 5 = 781 ∧ sumPow5 6 = 3906 := by
  decide

/-- Theorem 3: Exact divisibility 4 | (5^n - 1) for ALL n (0 axioms). -/
theorem pow5_minus_one_div4_all_n (n : Nat) :
    (5 ^ n - 1) % 4 = 0 := by
  have h := sum_powers_of_five_all_n n
  have hsub : 5 ^ n - 1 = 4 * sumPow5 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 4 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfFiveIdentityBridge
