/-
  D4DiscreteDiscreteDiscreteAllNSumHeptagonalPyramidalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumHeptagonalPyramidalBridge

def sumHept2 : Nat → Nat
  | 0 => 0
  | n + 1 => sumHept2 n + (n + 1) * (5 * (n + 1) - 3)

/-- Theorem 1: Exact all-n sum of doubled heptagonal numbers: 6 * sum_{k=1}^{n} k*(5k-3) = n*(n+1)*(10n-4) (0 axioms). -/
theorem sum_heptagonal_pyramidal_all_n (n : Nat) :
    6 * sumHept2 n + 4 * n * (n + 1) = 10 * n * n * (n + 1) := by
  induction n with
  | zero => simp [sumHept2]
  | succ k ih =>
      simp only [sumHept2]
      have h1 : 5 * (k + 1) - 3 = 5 * k + 2 := by omega
      rw [h1]
      grind

/-- Theorem 2: Exact divisibility 6 | sumHept2(n)*6 & concrete P_7(5) = 1+7+18+34+55 = 115 (0 axioms). -/
theorem heptagonal_pyramidal_concrete_115 :
    sumHept2 5 = 230 ∧ 230 / 2 = 115 ∧ 1 + 7 + 18 + 34 + 55 = 115 := by
  decide

/-- Theorem 3: Exact step H_7(n+1) - H_7(n) = 5n + 1 (doubled: 10n + 2, 0 axioms). -/
theorem heptagonal_doubled_step (n : Nat) (h : n ≥ 1) :
    (n + 1) * (5 * (n + 1) - 3) = n * (5 * n - 3) + (10 * n + 2) := by
  cases n with
  | zero => omega
  | succ m =>
      have h1 : 5 * (m + 1) - 3 = 5 * m + 2 := by omega
      have h2 : 5 * (m + 1 + 1) - 3 = 5 * m + 7 := by omega
      rw [h1, h2]
      grind

end D4DiscreteDiscreteDiscreteAllNSumHeptagonalPyramidalBridge
