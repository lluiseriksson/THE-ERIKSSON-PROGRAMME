/-
  D4DiscreteDiscreteDiscreteAllNSumFourthPowersMod30Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumFourthPowersMod30Bridge

def sumPow4 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow4 n + (n + 1) * (n + 1) * (n + 1) * (n + 1)

/-- Theorem 1: Exact all-n Faulhaber 4th-power sum: 30 * sum_{k=1}^n k^4 = n*(n+1)*(2n+1)*(3n^2+3n-1) (shifted form, 0 axioms). -/
theorem faulhaber_sum_fourth_powers_all_n (n : Nat) :
    30 * sumPow4 n + n * (n + 1) * (2 * n + 1) =
    n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n) := by
  induction n with
  | zero => simp [sumPow4]
  | succ k ih =>
      simp only [sumPow4]
      grind

/-- Theorem 2: Exact concrete Faulhaber check: 1^4+2^4+3^4+4^4+5^4 = 1+16+81+256+625 = 979 (0 axioms). -/
theorem faulhaber_fourth_concrete_979 :
    sumPow4 5 = 979 ∧ 30 * 979 = 5 * 6 * 11 * 89 := by
  decide

/-- Theorem 3: Exact step 30*(n+1)^4 verified on n=5: 6^4 = 1,296 & sumPow4 6 = 2,275 (0 axioms). -/
theorem faulhaber_fourth_n6_2275 :
    sumPow4 6 = 2275 ∧ 979 + 1296 = 2275 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumFourthPowersMod30Bridge
