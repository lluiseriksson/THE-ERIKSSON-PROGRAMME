/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfSevenBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfSevenBridge

def sumPow7 : Nat → Nat
  | 0 => 1
  | n + 1 => sumPow7 n + 7 ^ (n + 1)

/-- Theorem 1: Exact all-n geometric sum of powers of 7: 6 * sum_{j=0}^n 7^j + 1 = 7^(n+1) (0 axioms). -/
theorem sum_powers_of_7_all_n (n : Nat) :
    6 * sumPow7 n + 1 = 7 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow7]
      rw [Nat.pow_succ 7 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 6 | (7^m - 1) for ALL m : Nat (0 axioms). -/
theorem six_divides_7pow_minus_1 (m : Nat) :
    (7 ^ m - 1) % 6 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_7_all_n k
      omega

/-- Theorem 3: Concrete check: 1+7+49+343 = 400 = 20^2 & 6*400+1 = 2,401 = 7^4 (0 axioms). -/
theorem sum_powers_of_7_concrete_400 :
    sumPow7 3 = 400 ∧ 20 * 20 = 400 ∧ 6 * 400 + 1 = 2401 ∧ 7 ^ 4 = 2401 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfSevenBridge
