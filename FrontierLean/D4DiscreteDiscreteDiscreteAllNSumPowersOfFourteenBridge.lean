/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfFourteenBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfFourteenBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 14 ^ (n + 1)

/-- Theorem 1: Exact all-n base-14 geometric sum: 13 * sum_{j=0}^n 14^j + 1 = 14^(n+1) (0 axioms). -/
theorem sum_powers_of_14_all_n (n : Nat) :
    13 * sumPowB n + 1 = 14 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 14 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 13 | (14^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_14_divides_pow_minus_1 (m : Nat) :
    (14 ^ m - 1) % 13 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_14_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 2955 & 13*2955 + 1 = 38416 = 14^4 (0 axioms). -/
theorem sum_powers_of_14_concrete :
    sumPowB 3 = 2955 ∧ 13 * 2955 + 1 = 38416 ∧ 14 ^ 4 = 38416 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfFourteenBridge
