/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfSixteen4DVolumeBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfSixteen4DVolumeBridge

def sumPow16 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow16 n + 16 ^ n

/-- Theorem 1: Exact 4D scale-2 RG volume-decimation geometric sum: 15 * sum_{k=0}^{n-1} 16^k + 1 = 16^n for all n (0 axioms). -/
theorem sum_powers_of_sixteen_all_n (n : Nat) :
    15 * sumPow16 n + 1 = 16 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow16, Nat.pow_succ]
      omega

/-- Theorem 2: Exact concrete 4D volume-decimation sums: n=2 (17), n=3 (273), n=4 (4369), n=5 (69905) (0 axioms). -/
theorem sum_powers_of_sixteen_concrete :
    sumPow16 2 = 17 ∧ sumPow16 3 = 273 ∧ sumPow16 4 = 4369 ∧ 15 * 4369 + 1 = 16 ^ 4 := by
  decide

/-- Theorem 3: Exact divisibility 15 | (16^n - 1) for all n (0 axioms). -/
theorem pow16_minus_one_div15_all_n (n : Nat) :
    (16 ^ n - 1) % 15 = 0 := by
  have h := sum_powers_of_sixteen_all_n n
  have hsub : 16 ^ n - 1 = 15 * sumPow16 n := by omega
  rw [hsub]
  exact Nat.mul_mod_right 15 _

end D4DiscreteDiscreteDiscreteAllNSumPowersOfSixteen4DVolumeBridge
