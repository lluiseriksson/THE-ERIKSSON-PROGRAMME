/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtySixSq6Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtySixSq6Bridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 36 ^ (n + 1)

/-- Theorem 1: Exact all-n base-36 geometric sum: 35 * sum_{j=0}^n 36^j + 1 = 36^(n+1) (0 axioms). -/
theorem sum_powers_of_36_all_n (n : Nat) :
    35 * sumPowB n + 1 = 36 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 36 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 35 | (36^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_36_divides_pow_minus_1 (m : Nat) :
    (36 ^ m - 1) % 35 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_36_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 47989 & 35*47989 + 1 = 1679616 = 36^4 (0 axioms). -/
theorem sum_powers_of_36_concrete :
    sumPowB 3 = 47989 ∧ 35 * 47989 + 1 = 1679616 ∧ 36 ^ 4 = 1679616 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtySixSq6Bridge
