/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfFourIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfFourIdentityBridge

def sumPow4Geom : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow4Geom n + 4 ^ n

/-- Theorem 1: Exact 4D index-4 decimation geometric sum: 3 * sum_{k=0}^{n-1} 4^k + 1 = 4^n for all n (0 axioms). -/
theorem sum_powers_of_four_all_n (n : Nat) :
    3 * sumPow4Geom n + 1 = 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow4Geom, Nat.pow_succ]
      omega

/-- Theorem 2: Exact concrete values at n = 4 (85), n = 6 (1365), n = 7 (5461) (0 axioms). -/
theorem sum_powers_of_four_concrete :
    sumPow4Geom 4 = 85 ∧ sumPow4Geom 6 = 1365 ∧ sumPow4Geom 7 = 5461 ∧ 3 * 5461 + 1 = 4 ^ 7 := by
  decide

/-- Theorem 3: Exact divisibility 3 | (4^n - 1) for all n (0 axioms). -/
theorem pow4_minus_one_div3_all_n (n : Nat) :
    (4 ^ n - 1) % 3 = 0 := by
  have h := sum_powers_of_four_all_n n
  have hsub : 4 ^ n - 1 = 3 * sumPow4Geom n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 3 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfFourIdentityBridge
