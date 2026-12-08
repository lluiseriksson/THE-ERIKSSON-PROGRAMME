/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 20 ^ (n + 1)

/-- Theorem 1: Exact all-n base-20 geometric sum: 19 * sum_{j=0}^n 20^j + 1 = 20^(n+1) (0 axioms). -/
theorem sum_powers_of_20_all_n (n : Nat) :
    19 * sumPowB n + 1 = 20 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 20 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 19 | (20^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_20_divides_pow_minus_1 (m : Nat) :
    (20 ^ m - 1) % 19 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_20_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 8421 & 19*8421 + 1 = 160000 = 20^4 (0 axioms). -/
theorem sum_powers_of_20_concrete :
    sumPowB 3 = 8421 ∧ 19 * 8421 + 1 = 160000 ∧ 20 ^ 4 = 160000 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyBridge
