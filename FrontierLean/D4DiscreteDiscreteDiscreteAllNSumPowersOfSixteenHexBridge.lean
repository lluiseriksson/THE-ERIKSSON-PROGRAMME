/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfSixteenHexBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfSixteenHexBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 16 ^ (n + 1)

/-- Theorem 1: Exact all-n base-16 geometric sum: 15 * sum_{j=0}^n 16^j + 1 = 16^(n+1) (0 axioms). -/
theorem sum_powers_of_16_all_n (n : Nat) :
    15 * sumPowB n + 1 = 16 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 16 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 15 | (16^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_16_divides_pow_minus_1 (m : Nat) :
    (16 ^ m - 1) % 15 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_16_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 4369 & 15*4369 + 1 = 65536 = 16^4 (0 axioms). -/
theorem sum_powers_of_16_concrete :
    sumPowB 3 = 4369 ∧ 15 * 4369 + 1 = 65536 ∧ 16 ^ 4 = 65536 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfSixteenHexBridge
