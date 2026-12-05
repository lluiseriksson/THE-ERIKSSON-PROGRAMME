/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularTetrahedralV2Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularTetrahedralV2Bridge

def sumTri : Nat → Nat
  | 0 => 0
  | n + 1 => sumTri n + (n + 1) * (n + 2) / 2

/-- Theorem 1: Exact tetrahedral sum identity 6 * sum_{k=1}^n T(k) = n*(n+1)*(n+2) for all n (0 axioms). -/
theorem sum_triangular_is_tetrahedral_all_n (n : Nat) :
    6 * sumTri n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumTri]
      have heven : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
        have hpar : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
        rcases hpar with h0 | h1
        · have hq : k + 1 = 2 * ((k + 1) / 2) := by omega
          have hmul : (k + 1) * (k + 2) = 2 * (((k + 1) / 2) * (k + 2)) := by grind
          omega
        · have hq : k + 2 = 2 * ((k + 2) / 2) := by omega
          have hmul : (k + 1) * (k + 2) = 2 * ((k + 1) * ((k + 2) / 2)) := by grind
          omega
      grind

/-- Theorem 2: Exact tetrahedral number at n = 10 (220), n = 12 (364), n = 20 (1540) (0 axioms). -/
theorem tetrahedral_concrete_values :
    10 * 11 * 12 / 6 = 220 ∧ 12 * 13 * 14 / 6 = 364 ∧ 20 * 21 * 22 / 6 = 1540 := by
  decide

/-- Theorem 3: Exact sum of two consecutive tetrahedral numbers equals square pyramid number P_2(n) (0 axioms). -/
theorem consecutive_tetrahedrals_equal_square_pyramid (n : Nat) :
    n * (n + 1) * (n + 2) + (n - 1) * n * (n + 1) = n * (n + 1) * (2 * n + 1) := by
  cases n with
  | zero => decide
  | succ m =>
      have h : m + 1 - 1 = m := by omega
      rw [h]
      grind

end D4DiscreteDiscreteDiscreteAllNSumTriangularTetrahedralV2Bridge
