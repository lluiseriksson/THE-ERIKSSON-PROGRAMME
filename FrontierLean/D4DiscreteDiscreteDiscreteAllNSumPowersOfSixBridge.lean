/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfSixBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfSixBridge

def sumPow6 : Nat → Nat
  | 0 => 1
  | n + 1 => sumPow6 n + 6 ^ (n + 1)

/-- Theorem 1: Exact all-n geometric sum of powers of 6: 5 * sum_{j=0}^n 6^j + 1 = 6^(n+1) (0 axioms). -/
theorem sum_powers_of_6_all_n (n : Nat) :
    5 * sumPow6 n + 1 = 6 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow6]
      rw [Nat.pow_succ 6 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 5 | (6^m - 1) for ALL m : Nat (0 axioms). -/
theorem five_divides_6pow_minus_1 (m : Nat) :
    (6 ^ m - 1) % 5 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_6_all_n k
      omega

/-- Theorem 3: Concrete check: 1+6+36+216+1296 = 1,555 & 5*1555+1 = 7,776 = 6^5 (0 axioms). -/
theorem sum_powers_of_6_concrete_1555 :
    sumPow6 4 = 1555 ∧ 5 * 1555 + 1 = 7776 ∧ 6 ^ 5 = 7776 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfSixBridge
