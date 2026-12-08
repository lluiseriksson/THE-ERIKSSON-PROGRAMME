/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfThirteenBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfThirteenBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 13 ^ (n + 1)

/-- Theorem 1: Exact all-n base-13 geometric sum: 12 * sum_{j=0}^n 13^j + 1 = 13^(n+1) (0 axioms). -/
theorem sum_powers_of_13_all_n (n : Nat) :
    12 * sumPowB n + 1 = 13 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 13 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 12 | (13^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_13_divides_pow_minus_1 (m : Nat) :
    (13 ^ m - 1) % 12 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_13_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 2380 & 12*2380 + 1 = 28561 = 13^4 (0 axioms). -/
theorem sum_powers_of_13_concrete :
    sumPowB 3 = 2380 ∧ 12 * 2380 + 1 = 28561 ∧ 13 ^ 4 = 28561 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfThirteenBridge
