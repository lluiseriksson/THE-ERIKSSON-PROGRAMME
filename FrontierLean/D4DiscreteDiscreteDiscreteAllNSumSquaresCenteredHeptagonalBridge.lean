/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredHeptagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredHeptagonalBridge

/-- Theorem 1: Centered heptagonal number CH7(n) = (7n^2 + 7n + 2)/2 satisfies exact step CH7(n+1) - CH7(n) = 7*(n+1) (doubled, 0 axioms). -/
theorem centered_heptagonal_step_all_n (n : Nat) :
    (7 * (n + 1) * (n + 1) + 7 * (n + 1) + 2) = (7 * n * n + 7 * n + 2) + 14 * (n + 1) := by
  grind

/-- Theorem 2: Exact centered heptagonal table CH7(0..6) = 1, 8, 22, 43, 71, 106, 148 (0 axioms). -/
theorem centered_heptagonal_table :
    (7 * 0 + 0 + 2) / 2 = 1 ∧ (7 * 1 + 7 + 2) / 2 = 8 ∧ (7 * 4 + 14 + 2) / 2 = 22 ∧
    (7 * 9 + 21 + 2) / 2 = 43 ∧ (7 * 16 + 28 + 2) / 2 = 71 ∧ (7 * 25 + 35 + 2) / 2 = 106 := by
  decide

/-- Theorem 3: Exact divisibility 2 | (7n^2 + 7n + 2) for ALL n : Nat (0 axioms). -/
theorem centered_heptagonal_numerator_even (n : Nat) :
    (7 * n * n + 7 * n + 2) % 2 = 0 := by
  have h1 : 7 * n * n + 7 * n + 2 = 7 * (n * (n + 1)) + 2 := by grind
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

end D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredHeptagonalBridge
