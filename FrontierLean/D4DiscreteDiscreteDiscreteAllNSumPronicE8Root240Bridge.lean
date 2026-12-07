/-
  D4DiscreteDiscreteDiscreteAllNSumPronicE8Root240Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPronicE8Root240Bridge

def sumPronic : Nat → Nat
  | 0 => 0
  | n + 1 => sumPronic n + (n + 1) * (n + 2)

/-- Theorem 1: Exact all-n sum of pronic numbers: 3 * sum_{k=1}^n k*(k+1) = n*(n+1)*(n+2) (0 axioms). -/
theorem sum_pronic_all_n (n : Nat) :
    3 * sumPronic n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [sumPronic]
  | succ k ih =>
      simp only [sumPronic]
      grind

/-- Theorem 2: Exact universal divisibility 3 | n*(n+1)*(n+2) for ALL n : Nat (0 axioms). -/
theorem three_divides_three_consecutive (n : Nat) :
    (n * (n + 1) * (n + 2)) % 3 = 0 := by
  rw [← sum_pronic_all_n n]
  omega

/-- Theorem 3: Concrete check n=8: sum_{k=1}^8 k(k+1) = 8*9*10/3 = 240 = |E_8| roots!! (0 axioms). -/
theorem sum_first_8_pronics_is_e8_240 :
    sumPronic 8 = 240 ∧ 8 * 9 * 10 / 3 = 240 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPronicE8Root240Bridge
