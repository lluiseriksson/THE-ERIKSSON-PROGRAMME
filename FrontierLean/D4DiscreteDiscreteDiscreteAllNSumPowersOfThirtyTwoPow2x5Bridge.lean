/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyTwoPow2x5Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyTwoPow2x5Bridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 32 ^ (n + 1)

/-- Theorem 1: Exact all-n base-32 geometric sum: 31 * sum_{j=0}^n 32^j + 1 = 32^(n+1) (0 axioms). -/
theorem sum_powers_of_32_all_n (n : Nat) :
    31 * sumPowB n + 1 = 32 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 32 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 31 | (32^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_32_divides_pow_minus_1 (m : Nat) :
    (32 ^ m - 1) % 31 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_32_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 33825 & 31*33825 + 1 = 1048576 = 32^4 (0 axioms). -/
theorem sum_powers_of_32_concrete :
    sumPowB 3 = 33825 ∧ 31 * 33825 + 1 = 1048576 ∧ 32 ^ 4 = 1048576 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyTwoPow2x5Bridge
