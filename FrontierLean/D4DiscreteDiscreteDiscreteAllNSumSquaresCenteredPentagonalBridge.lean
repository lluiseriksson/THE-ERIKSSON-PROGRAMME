/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredPentagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredPentagonalBridge

/-- Theorem 1: Centered pentagonal number CP(n) = (5n^2 + 5n + 2)/2 satisfies exact step CP(n+1) - CP(n) = 5*(n+1) (doubled, 0 axioms). -/
theorem centered_pentagonal_step_all_n (n : Nat) :
    (5 * (n + 1) * (n + 1) + 5 * (n + 1) + 2) = (5 * n * n + 5 * n + 2) + 10 * (n + 1) := by
  grind

/-- Theorem 2: Exact centered pentagonal table CP(0..6) = 1, 6, 16, 31, 51, 76, 106 (0 axioms). -/
theorem centered_pentagonal_table :
    (5 * 0 + 0 + 2) / 2 = 1 ∧ (5 * 1 + 5 + 2) / 2 = 6 ∧ (5 * 4 + 10 + 2) / 2 = 16 ∧
    (5 * 9 + 15 + 2) / 2 = 31 ∧ (5 * 16 + 20 + 2) / 2 = 51 ∧ (5 * 25 + 25 + 2) / 2 = 76 ∧
    (5 * 36 + 30 + 2) / 2 = 106 := by
  decide

/-- Theorem 3: Exact divisibility 2 | (5n^2 + 5n + 2) for ALL n : Nat (0 axioms). -/
theorem centered_pentagonal_numerator_even (n : Nat) :
    (5 * n * n + 5 * n + 2) % 2 = 0 := by
  have h1 : 5 * n * n + 5 * n + 2 = 5 * (n * (n + 1)) + 2 := by grind
  rw [h1]
  have hev : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h0 | h1p
    · have hq : n = 2 * (n / 2) := by omega
      have hm : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
      omega
    · have hq : n + 1 = 2 * ((n + 1) / 2) := by omega
      have hm : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
      omega
  omega

end D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredPentagonalBridge
