/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyFourD4Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyFourD4Bridge

def sumPow24 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow24 n + 24 ^ n

/-- Theorem 1: Exact base-|D_4| (base-24!) geometric series: 23 * sum_{k=0}^{n-1} 24^k + 1 = 24^n for ALL n (0 axioms). -/
theorem sum_powers_of_24_d4_all_n (n : Nat) :
    23 * sumPow24 n + 1 = 24 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow24, Nat.pow_succ]
      omega

/-- Theorem 2: Exact concrete D_4 base-24 sums: n=2 (25 = 5^2), n=3 (601 prime!), n=4 (14,425) (0 axioms). -/
theorem sum_powers_of_24_d4_concrete :
    sumPow24 2 = 25 ∧ sumPow24 3 = 601 ∧ sumPow24 4 = 14425 ∧ 23 * 14425 + 1 = 24 ^ 4 := by
  decide

/-- Theorem 3: Exact divisibility 23 | (24^n - 1) for ALL n (23 = Cycle #23!!, 0 axioms). -/
theorem pow24_minus_one_div23_all_n (n : Nat) :
    (24 ^ n - 1) % 23 = 0 := by
  have h := sum_powers_of_24_d4_all_n n
  have hsub : 24 ^ n - 1 = 23 * sumPow24 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 23 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyFourD4Bridge
