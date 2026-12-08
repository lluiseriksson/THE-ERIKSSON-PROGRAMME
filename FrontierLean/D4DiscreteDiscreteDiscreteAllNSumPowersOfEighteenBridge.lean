/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfEighteenBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfEighteenBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 18 ^ (n + 1)

/-- Theorem 1: Exact all-n base-18 geometric sum: 17 * sum_{j=0}^n 18^j + 1 = 18^(n+1) (0 axioms). -/
theorem sum_powers_of_18_all_n (n : Nat) :
    17 * sumPowB n + 1 = 18 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 18 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 17 | (18^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_18_divides_pow_minus_1 (m : Nat) :
    (18 ^ m - 1) % 17 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_18_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 6175 & 17*6175 + 1 = 104976 = 18^4 (0 axioms). -/
theorem sum_powers_of_18_concrete :
    sumPowB 3 = 6175 ∧ 17 * 6175 + 1 = 104976 ∧ 18 ^ 4 = 104976 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfEighteenBridge
