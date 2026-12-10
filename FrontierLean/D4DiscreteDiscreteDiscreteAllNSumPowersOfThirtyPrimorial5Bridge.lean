/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyPrimorial5Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyPrimorial5Bridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 30 ^ (n + 1)

/-- Theorem 1: Exact all-n base-30 geometric sum: 29 * sum_{j=0}^n 30^j + 1 = 30^(n+1) (0 axioms). -/
theorem sum_powers_of_30_all_n (n : Nat) :
    29 * sumPowB n + 1 = 30 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 30 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 29 | (30^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_30_divides_pow_minus_1 (m : Nat) :
    (30 ^ m - 1) % 29 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_30_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 27931 & 29*27931 + 1 = 810000 = 30^4 (0 axioms). -/
theorem sum_powers_of_30_concrete :
    sumPowB 3 = 27931 ∧ 29 * 27931 + 1 = 810000 ∧ 30 ^ 4 = 810000 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfThirtyPrimorial5Bridge
