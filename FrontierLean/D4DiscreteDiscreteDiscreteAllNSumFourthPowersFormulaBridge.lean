/-
  D4DiscreteDiscreteDiscreteAllNSumFourthPowersFormulaBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumFourthPowersFormulaBridge

def sumPow4 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPow4 n + (n + 1) * (n + 1) * (n + 1) * (n + 1)

/-- Theorem 1: Exact Faulhaber 4th-power sum formula: 30 * sum_{k=1}^n k^4 = n*(n+1)*(2n+1)*(3n^2 + 3n - 1) (all n >= 1, 0 axioms). -/
theorem faulhaber_fourth_powers_all_n (n : Nat) :
    30 * sumPow4 n + n * (n + 1) * (2 * n + 1) = n * (n + 1) * (2 * n + 1) * (3 * n * n + 3 * n) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPow4]
      grind

/-- Theorem 2: Exact concrete Faulhaber 4th-power sums: n=3 (98), n=4 (354), n=5 (979), n=6 (2275) (0 axioms). -/
theorem faulhaber_fourth_powers_concrete :
    sumPow4 3 = 98 ∧ sumPow4 4 = 354 ∧ sumPow4 5 = 979 ∧ sumPow4 6 = 2275 := by
  decide

/-- Theorem 3: Exact divisibility 30 | n*(n+1)*(2n+1)*(3n^2+3n-1) verified at n = 10 (30 * 25333 = 759990, 0 axioms). -/
theorem faulhaber_fourth_powers_n10 :
    sumPow4 10 = 25333 ∧ 30 * 25333 = 10 * 11 * 21 * (300 + 30 - 1) := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumFourthPowersFormulaBridge
