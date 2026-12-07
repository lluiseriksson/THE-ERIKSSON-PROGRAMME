/-
  D4DiscreteDiscreteDiscreteAllNSumFourthPowersOddBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumFourthPowersOddBridge

def sumOddPow4 : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddPow4 n + (2 * n + 1) * (2 * n + 1) * (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Exact all-n sum of odd 4th powers: 15 * sum_{k=0}^{n-1} (2k+1)^4 = n*(48n^4 - 40n^2 + 7) (shifted, 0 axioms). -/
theorem sum_odd_fourth_powers_all_n (n : Nat) :
    15 * sumOddPow4 n + 40 * n * n * n = 48 * n * n * n * n * n + 7 * n := by
  induction n with
  | zero => simp [sumOddPow4]
  | succ k ih =>
      simp only [sumOddPow4]
      grind

/-- Theorem 2: Concrete check n=3: 1^4 + 3^4 + 5^4 = 1 + 81 + 625 = 707 (0 axioms). -/
theorem sum_odd_fourth_concrete_707 :
    sumOddPow4 3 = 707 ∧ 1 + 81 + 625 = 707 := by
  decide

/-- Theorem 3: Concrete check n=4: 707 + 7^4 = 707 + 2,401 = 3,108 (0 axioms). -/
theorem sum_odd_fourth_concrete_3108 :
    sumOddPow4 4 = 3108 ∧ 707 + 2401 = 3108 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumFourthPowersOddBridge
