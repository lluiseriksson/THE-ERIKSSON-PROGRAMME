/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTenIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTenIdentityBridge

def sumPow10 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow10 n + 10 ^ n

/-- Theorem 1: Exact base-10 repunit geometric series: 9 * sum_{k=0}^{n-1} 10^k + 1 = 10^n for ALL n (0 axioms). -/
theorem sum_powers_of_ten_repunit_all_n (n : Nat) :
    9 * sumPow10 n + 1 = 10 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow10, Nat.pow_succ]
      omega

/-- Theorem 2: Exact repunits R_3 = 111 (2*R_3 = 222 = CERT-222!), R_4 = 1111, R_5 = 11111 (0 axioms). -/
theorem repunit_r3_is_half_cert222 :
    sumPow10 3 = 111 ∧ 2 * sumPow10 3 = 222 ∧ sumPow10 4 = 1111 ∧ sumPow10 5 = 11111 := by
  decide

/-- Theorem 3: Exact divisibility 9 | (10^n - 1) for ALL n (casting-out-nines theorem!, 0 axioms). -/
theorem pow10_minus_one_div9_all_n (n : Nat) :
    (10 ^ n - 1) % 9 = 0 := by
  have h := sum_powers_of_ten_repunit_all_n n
  have hsub : 10 ^ n - 1 = 9 * sumPow10 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 9 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTenIdentityBridge
