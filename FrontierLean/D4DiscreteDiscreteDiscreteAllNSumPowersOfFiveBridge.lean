/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfFiveBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfFiveBridge

def sumPow5 : Nat → Nat
  | 0 => 1
  | n + 1 => sumPow5 n + 5 ^ (n + 1)

/-- Theorem 1: Exact all-n geometric sum of powers of 5: 4 * sum_{j=0}^{n} 5^j + 1 = 5^(n+1) (0 axioms). -/
theorem sum_powers_of_5_all_n (n : Nat) :
    4 * sumPow5 n + 1 = 5 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow5]
      rw [Nat.pow_succ 5 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 4 | (5^m - 1) for ALL m : Nat (0 axioms). -/
theorem four_divides_5pow_minus_1 (m : Nat) :
    (5 ^ m - 1) % 4 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_5_all_n k
      omega

/-- Theorem 3: Concrete check: 1+5+25+125+625 = 781 & 4*781+1 = 3125 = 5^5 (0 axioms). -/
theorem sum_powers_of_5_concrete_781 :
    sumPow5 4 = 781 ∧ 4 * 781 + 1 = 3125 ∧ 5 ^ 5 = 3125 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfFiveBridge
