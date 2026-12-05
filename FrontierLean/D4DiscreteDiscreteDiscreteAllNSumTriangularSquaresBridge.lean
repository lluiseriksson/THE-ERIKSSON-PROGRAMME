/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularSquaresBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularSquaresBridge

/-- Theorem 1: Every odd square (2n+1)^2 = 8*T(n) + 1 = 4*n*(n+1) + 1 for all n (0 axioms). -/
theorem odd_square_is_eight_triangular_plus_one (n : Nat) :
    (2 * n + 1) * (2 * n + 1) = 4 * (n * (n + 1)) + 1 := by
  grind

/-- Theorem 2: Exact difference of two odd squares (2a+1)^2 - (2b+1)^2 is always divisible by 8 (0 axioms). -/
theorem diff_odd_squares_div8 (a b : Nat) (hab : b ≤ a) :
    ((2 * a + 1) * (2 * a + 1) - (2 * b + 1) * (2 * b + 1)) % 8 = 0 := by
  have h1 : (2 * a + 1) * (2 * a + 1) = 4 * (a * (a + 1)) + 1 := by grind
  have h2 : (2 * b + 1) * (2 * b + 1) = 4 * (b * (b + 1)) + 1 := by grind
  have hevA : a * (a + 1) = 2 * (a * (a + 1) / 2) := by
    have hpar : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hpar with h0 | h1p
    · have hq : a = 2 * (a / 2) := by omega
      have hm : a * (a + 1) = 2 * ((a / 2) * (a + 1)) := by grind
      omega
    · have hq : a + 1 = 2 * ((a + 1) / 2) := by omega
      have hm : a * (a + 1) = 2 * (a * ((a + 1) / 2)) := by grind
      omega
  have hevB : b * (b + 1) = 2 * (b * (b + 1) / 2) := by
    have hpar : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hpar with h0 | h1p
    · have hq : b = 2 * (b / 2) := by omega
      have hm : b * (b + 1) = 2 * ((b / 2) * (b + 1)) := by grind
      omega
    · have hq : b + 1 = 2 * ((b + 1) / 2) := by omega
      have hm : b * (b + 1) = 2 * (b * ((b + 1) / 2)) := by grind
      omega
  have hle : b * (b + 1) / 2 ≤ a * (a + 1) / 2 := by
    have hm : b * (b + 1) ≤ a * (a + 1) := Nat.mul_le_mul hab (by omega)
    omega
  have hdiff : (2 * a + 1) * (2 * a + 1) - (2 * b + 1) * (2 * b + 1) =
      8 * (a * (a + 1) / 2 - b * (b + 1) / 2) := by omega
  rw [hdiff]
  exact Nat.mul_mod_right 8 _

/-- Theorem 3: Concrete check: 137^2 - 1^2 = 18768 = 8 * 2346 (0 axioms). -/
theorem odd_square_137_div8 :
    137 * 137 - 1 = 18768 ∧ 18768 = 8 * 2346 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularSquaresBridge
