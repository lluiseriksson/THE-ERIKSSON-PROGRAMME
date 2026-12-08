/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyOneBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyOneBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 21 ^ (n + 1)

/-- Theorem 1: Exact all-n base-21 geometric sum: 20 * sum_{j=0}^n 21^j + 1 = 21^(n+1) (0 axioms). -/
theorem sum_powers_of_21_all_n (n : Nat) :
    20 * sumPowB n + 1 = 21 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 21 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 20 | (21^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_21_divides_pow_minus_1 (m : Nat) :
    (21 ^ m - 1) % 20 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_21_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 9724 & 20*9724 + 1 = 194481 = 21^4 (0 axioms). -/
theorem sum_powers_of_21_concrete :
    sumPowB 3 = 9724 ∧ 20 * 9724 + 1 = 194481 ∧ 21 ^ 4 = 194481 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyOneBridge
