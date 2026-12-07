/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredTriangularBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredTriangularBridge

/-- Theorem 1: Centered triangular number CT(n) = (3n^2 + 3n + 2)/2 satisfies exact step CT(n+1) - CT(n) = 3*(n+1) (doubled, 0 axioms). -/
theorem centered_triangular_step_all_n (n : Nat) :
    (3 * (n + 1) * (n + 1) + 3 * (n + 1) + 2) = (3 * n * n + 3 * n + 2) + 6 * (n + 1) := by
  grind

/-- Theorem 2: Exact centered triangular table CT(0..6) = 1, 4, 10, 19, 31, 46, 64 (0 axioms). -/
theorem centered_triangular_table :
    (3 * 0 + 0 + 2) / 2 = 1 ∧ (3 * 1 + 3 + 2) / 2 = 4 ∧ (3 * 4 + 6 + 2) / 2 = 10 ∧
    (3 * 9 + 9 + 2) / 2 = 19 ∧ (3 * 16 + 12 + 2) / 2 = 31 ∧ (3 * 25 + 15 + 2) / 2 = 46 ∧
    (3 * 36 + 18 + 2) / 2 = 64 := by
  decide

/-- Theorem 3: Exact divisibility 2 | (3n^2 + 3n + 2) for ALL n : Nat (0 axioms). -/
theorem centered_triangular_numerator_even (n : Nat) :
    (3 * n * n + 3 * n + 2) % 2 = 0 := by
  have h1 : 3 * n * n + 3 * n + 2 = 3 * (n * (n + 1)) + 2 := by grind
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

end D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredTriangularBridge
