/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyFiveBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyFiveBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 25 ^ (n + 1)

/-- Theorem 1: Exact all-n base-25 geometric sum: 24 * sum_{j=0}^n 25^j + 1 = 25^(n+1) (0 axioms). -/
theorem sum_powers_of_25_all_n (n : Nat) :
    24 * sumPowB n + 1 = 25 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 25 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 24 | (25^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_25_divides_pow_minus_1 (m : Nat) :
    (25 ^ m - 1) % 24 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_25_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 16276 & 24*16276 + 1 = 390625 = 25^4 (0 axioms). -/
theorem sum_powers_of_25_concrete :
    sumPowB 3 = 16276 ∧ 24 * 16276 + 1 = 390625 ∧ 25 ^ 4 = 390625 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyFiveBridge
