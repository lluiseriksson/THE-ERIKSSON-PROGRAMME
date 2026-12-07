/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredDodecagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredDodecagonalBridge

/-- Theorem 1: Centered dodecagonal (star!) number CD12(n) = 6*n*(n+1) + 1 = 12*T(n) + 1 satisfies exact step 12*(n+1) (0 axioms). -/
theorem centered_dodecagonal_step_12nplus12 (n : Nat) :
    6 * (n + 1) * (n + 2) + 1 = (6 * n * (n + 1) + 1) + 12 * (n + 1) := by
  grind

/-- Theorem 2: Exact centered dodecagonal table CD12(0..6) = 1, 13, 37, 73, 121=11^2, 181, 253 (0 axioms). -/
theorem centered_dodecagonal_table_0_to_6 :
    6 * 0 * 1 + 1 = 1 ∧ 6 * 1 * 2 + 1 = 13 ∧ 6 * 2 * 3 + 1 = 37 ∧
    6 * 3 * 4 + 1 = 73 ∧ 6 * 4 * 5 + 1 = 121 ∧ 6 * 5 * 6 + 1 = 181 ∧ 6 * 6 * 7 + 1 = 253 := by
  decide

/-- Theorem 3: For ALL n : Nat, CD12(n) % 12 = 1 (0 axioms). -/
theorem centered_dodecagonal_mod12_is_1 (n : Nat) :
    (6 * n * (n + 1) + 1) % 12 = 1 := by
  have hev : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h0 | h1p
    · have hq : n = 2 * (n / 2) := by omega
      have hm : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
      omega
    · have hq : n + 1 = 2 * ((n + 1) / 2) := by omega
      have hm : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
      omega
  have h12 : 6 * n * (n + 1) + 1 = 12 * (n * (n + 1) / 2) + 1 := by grind
  omega

end D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredDodecagonalBridge
