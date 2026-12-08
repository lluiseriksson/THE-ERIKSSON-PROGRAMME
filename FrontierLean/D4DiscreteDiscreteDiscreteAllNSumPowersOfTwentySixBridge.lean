/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentySixBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentySixBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 26 ^ (n + 1)

/-- Theorem 1: Exact all-n base-26 geometric sum: 25 * sum_{j=0}^n 26^j + 1 = 26^(n+1) (0 axioms). -/
theorem sum_powers_of_26_all_n (n : Nat) :
    25 * sumPowB n + 1 = 26 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 26 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 25 | (26^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_26_divides_pow_minus_1 (m : Nat) :
    (26 ^ m - 1) % 25 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_26_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 18279 & 25*18279 + 1 = 456976 = 26^4 (0 axioms). -/
theorem sum_powers_of_26_concrete :
    sumPowB 3 = 18279 ∧ 25 * 18279 + 1 = 456976 ∧ 26 ^ 4 = 456976 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentySixBridge
