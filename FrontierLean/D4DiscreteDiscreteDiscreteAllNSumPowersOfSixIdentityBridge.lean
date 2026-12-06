/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfSixIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfSixIdentityBridge

def sumPow6 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow6 n + 6 ^ n

/-- Theorem 1: Exact base-6 geometric series: 5 * sum_{k=0}^{n-1} 6^k + 1 = 6^n for ALL n (0 axioms). -/
theorem sum_powers_of_six_all_n (n : Nat) :
    5 * sumPow6 n + 1 = 6 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow6, Nat.pow_succ]
      omega

/-- Theorem 2: Exact concrete values at n = 3 (43), n = 4 (259), n = 5 (1555), n = 6 (9331) (0 axioms). -/
theorem sum_powers_of_six_concrete :
    sumPow6 3 = 43 ∧ sumPow6 4 = 259 ∧ sumPow6 5 = 1555 ∧ sumPow6 6 = 9331 := by
  decide

/-- Theorem 3: Exact divisibility 5 | (6^n - 1) for ALL n (0 axioms). -/
theorem pow6_minus_one_div5_all_n (n : Nat) :
    (6 ^ n - 1) % 5 = 0 := by
  have h := sum_powers_of_six_all_n n
  have hsub : 6 ^ n - 1 = 5 * sumPow6 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 5 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfSixIdentityBridge
