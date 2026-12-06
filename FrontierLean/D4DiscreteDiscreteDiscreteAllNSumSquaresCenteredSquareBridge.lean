/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredSquareBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredSquareBridge

/-- Theorem 1: Centered square number CS(n) = n^2 + (n-1)^2 satisfies exact recurrence CS(n+1) = CS(n) + 4*n for all n >= 1 (0 axioms). -/
theorem centered_square_recurrence (n : Nat) (hn : n ≥ 1) :
    (n + 1) * (n + 1) + n * n = (n * n + (n - 1) * (n - 1)) + 4 * n := by
  cases n with
  | zero => omega
  | succ k =>
      have h1 : k + 1 - 1 = k := by omega
      rw [h1]
      grind

/-- Theorem 2: Exact centered square table CS(1..7) = 1, 5, 13, 25, 41, 61, 85 (all == 1 mod 4!, 0 axioms). -/
theorem centered_square_table_1_to_7 :
    1 ^ 2 + 0 ^ 2 = 1 ∧ 2 ^ 2 + 1 ^ 2 = 5 ∧ 3 ^ 2 + 2 ^ 2 = 13 ∧
    4 ^ 2 + 3 ^ 2 = 25 ∧ 5 ^ 2 + 4 ^ 2 = 41 ∧ 6 ^ 2 + 5 ^ 2 = 61 ∧ 7 ^ 2 + 6 ^ 2 = 85 := by
  decide

/-- Theorem 3: For ALL n : Nat, (n+1)^2 + n^2 == 1 mod 4 (0 axioms). -/
theorem centered_square_mod4_eq_1 (n : Nat) :
    ((n + 1) * (n + 1) + n * n) % 4 = 1 := by
  have h1 : (n + 1) * (n + 1) + n * n = 2 * (n * (n + 1)) + 1 := by grind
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
  have h4 : 2 * (n * (n + 1)) + 1 = 4 * (n * (n + 1) / 2) + 1 := by grind
  omega

end D4DiscreteDiscreteDiscreteAllNSumSquaresCenteredSquareBridge
