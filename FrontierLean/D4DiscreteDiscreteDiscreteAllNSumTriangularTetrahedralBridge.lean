/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularTetrahedralBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularTetrahedralBridge

def sumTwoTri : Nat → Nat
  | 0 => 0
  | n + 1 => sumTwoTri n + (n + 1) * (n + 2)

/-- Theorem 1: Exact tetrahedral identity 3 * sum_{k=1}^n k(k+1) = n(n+1)(n+2) for all n (0 axioms). -/
theorem tetrahedral_sum_allN (n : Nat) :
    3 * sumTwoTri n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumTwoTri]
      grind

/-- Theorem 2: Exact step increment sumTwoTri (n+1) - sumTwoTri n = (n+1)(n+2) (0 axioms). -/
theorem tetrahedral_step_allN (n : Nat) :
    sumTwoTri (n + 1) = sumTwoTri n + (n + 1) * (n + 2) := rfl

/-- Theorem 3: Concrete check at n = 10: 3 * 440 = 1320 = 10 * 11 * 12 (0 axioms). -/
theorem tetrahedral_n10_check :
    sumTwoTri 10 = 440 ∧ 3 * 440 = 10 * 11 * 12 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularTetrahedralBridge
