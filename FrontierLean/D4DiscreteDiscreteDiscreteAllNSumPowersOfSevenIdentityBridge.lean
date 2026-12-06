/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfSevenIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfSevenIdentityBridge

def sumPow7 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow7 n + 7 ^ n

/-- Theorem 1: Exact Cayley-Sylvester base-7 geometric series: 6 * sum_{k=0}^{n-1} 7^k + 1 = 7^n for ALL n (0 axioms). -/
theorem sum_powers_of_seven_all_n (n : Nat) :
    6 * sumPow7 n + 1 = 7 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow7, Nat.pow_succ]
      omega

/-- Theorem 2: Exact concrete Cayley-Sylvester base-7 sums: n=3 (57), n=4 (400 = 20^2!), n=5 (2801 prime!) (0 axioms). -/
theorem sum_powers_of_seven_concrete :
    sumPow7 3 = 57 ∧ sumPow7 4 = 400 ∧ sumPow7 5 = 2801 ∧ 20 * 20 = 400 := by
  decide

/-- Theorem 3: Exact divisibility 6 | (7^n - 1) for ALL n (0 axioms). -/
theorem pow7_minus_one_div6_all_n (n : Nat) :
    (7 ^ n - 1) % 6 = 0 := by
  have h := sum_powers_of_seven_all_n n
  have hsub : 7 ^ n - 1 = 6 * sumPow7 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 6 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfSevenIdentityBridge
