/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentySevenCube3Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentySevenCube3Bridge

def sumPowB : Nat → Nat
  | 0 => 1
  | n + 1 => sumPowB n + 27 ^ (n + 1)

/-- Theorem 1: Exact all-n base-27 geometric sum: 26 * sum_{j=0}^n 27^j + 1 = 27^(n+1) (0 axioms). -/
theorem sum_powers_of_27_all_n (n : Nat) :
    26 * sumPowB n + 1 = 27 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPowB]
      rw [Nat.pow_succ 27 (k + 1)]
      omega

/-- Theorem 2: Exact universal divisibility 26 | (27^m - 1) for ALL m : Nat (0 axioms). -/
theorem base_27_divides_pow_minus_1 (m : Nat) :
    (27 ^ m - 1) % 26 = 0 := by
  cases m with
  | zero => decide
  | succ k =>
      have h := sum_powers_of_27_all_n k
      omega

/-- Theorem 3: Concrete check n=3: sum = 20440 & 26*20440 + 1 = 531441 = 27^4 (0 axioms). -/
theorem sum_powers_of_27_concrete :
    sumPowB 3 = 20440 ∧ 26 * 20440 + 1 = 531441 ∧ 27 ^ 4 = 531441 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwentySevenCube3Bridge
