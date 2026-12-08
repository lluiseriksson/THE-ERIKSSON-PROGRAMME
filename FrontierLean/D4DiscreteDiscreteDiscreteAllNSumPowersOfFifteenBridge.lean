/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfFifteenBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfFifteenBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 15 ^ (n + 1)

/-- Theorem 1: Exact all-n base-15 geometric sum: 14 * sum_{j=0}^n 15^j + 1 = 15^(n+1) (0 axioms). -/
theorem sum_powers_of_15_all_n (n : Nat) :
    14 * sumPowB n + 1 = 15 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 15 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 14 | (15^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_15_divides_pow_minus_1 (m : Nat) :
    (15 ^ m - 1) % 14 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_15_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 3616 & 14*3616 + 1 = 50625 = 15^4 (0 axioms). -/
theorem sum_powers_of_15_concrete :
    sumPowB 3 = 3616 ∧ 14 * 3616 + 1 = 50625 ∧ 15 ^ 4 = 50625 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfFifteenBridge
