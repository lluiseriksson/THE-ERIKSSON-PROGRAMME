/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyOneMers5Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyOneMers5Bridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 31 ^ (n + 1)

/-- Theorem 1: Exact all-n base-31 geometric sum: 30 * sum_{j=0}^n 31^j + 1 = 31^(n+1) (0 axioms). -/
theorem sum_powers_of_31_all_n (n : Nat) :
    30 * sumPowB n + 1 = 31 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 31 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 30 | (31^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_31_divides_pow_minus_1 (m : Nat) :
    (31 ^ m - 1) % 30 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_31_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 30784 & 30*30784 + 1 = 923521 = 31^4 (0 axioms). -/
theorem sum_powers_of_31_concrete :
    sumPowB 3 = 30784 ∧ 30 * 30784 + 1 = 923521 ∧ 31 ^ 4 = 923521 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyOneMers5Bridge
