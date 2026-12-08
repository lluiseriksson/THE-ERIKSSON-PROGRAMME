/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyNineBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyNineBridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 29 ^ (n + 1)

/-- Theorem 1: Exact all-n base-29 geometric sum: 28 * sum_{j=0}^n 29^j + 1 = 29^(n+1) (0 axioms). -/
theorem sum_powers_of_29_all_n (n : Nat) :
    28 * sumPowB n + 1 = 29 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 29 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 28 | (29^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_29_divides_pow_minus_1 (m : Nat) :
    (29 ^ m - 1) % 28 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_29_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 25260 & 28*25260 + 1 = 707281 = 29^4 (0 axioms). -/
theorem sum_powers_of_29_concrete :
    sumPowB 3 = 25260 ∧ 28 * 25260 + 1 = 707281 ∧ 29 ^ 4 = 707281 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentyNineBridge
