/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyEightPerf2Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyEightPerf2Bridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 28 ^ (n + 1)

/-- Theorem 1: Exact all-n base-28 geometric sum: 27 * sum_{j=0}^n 28^j + 1 = 28^(n+1) (0 axioms). -/
theorem sum_powers_of_28_all_n (n : Nat) :
    27 * sumPowB n + 1 = 28 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 28 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 27 | (28^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_28_divides_pow_minus_1 (m : Nat) :
    (28 ^ m - 1) % 27 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_28_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 22765 & 27*22765 + 1 = 614656 = 28^4 (0 axioms). -/
theorem sum_powers_of_28_concrete :
    sumPowB 3 = 22765 ∧ 27 * 22765 + 1 = 614656 ∧ 28 ^ 4 = 614656 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyEightPerf2Bridge
