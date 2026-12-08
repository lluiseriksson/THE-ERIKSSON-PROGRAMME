/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyTwoBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyTwoBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 22 ^ (n + 1)

/-- Theorem 1: Exact all-n base-22 geometric sum: 21 * sum_{j=0}^n 22^j + 1 = 22^(n+1) (0 axioms). -/
theorem sum_powers_of_22_all_n (n : Nat) :
    21 * sumPowB n + 1 = 22 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 22 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 21 | (22^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_22_divides_pow_minus_1 (m : Nat) :
    (22 ^ m - 1) % 21 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_22_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 11155 & 21*11155 + 1 = 234256 = 22^4 (0 axioms). -/
theorem sum_powers_of_22_concrete :
    sumPowB 3 = 11155 ∧ 21 * 11155 + 1 = 234256 ∧ 22 ^ 4 = 234256 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyTwoBridge
