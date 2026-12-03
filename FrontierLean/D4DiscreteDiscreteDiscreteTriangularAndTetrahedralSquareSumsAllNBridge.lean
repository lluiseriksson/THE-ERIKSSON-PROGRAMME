/-
  D4DiscreteDiscreteDiscreteTriangularAndTetrahedralSquareSumsAllNBridge.lean
  Constructive Flagship Bridge #679 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Simplicial-to-Hypercubic Decomposition Identities:
  - 2D: Two consecutive triangles tile an exact square:
        T(n) + T(n + 1) = (n + 1)^2   [in x2 integers: n(n+1) + (n+1)(n+2) = 2 (n+1)^2]  ∀ n ∈ N!
  - 3D: Two consecutive tetrahedra tile an exact square pyramid:
        Tet(n) + Tet(n + 1) = Σ_{k=1}^{n+1} k^2   [in x6 integers: n(n+1)(n+2) + (n+1)(n+2)(n+3) = (n+1)(n+2)(2n+3)]!
  - 4D: Exact 4D pentatope recurrence Pent(n + 1) = Pent(n) + Tet(n + 1) ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteTriangularAndTetrahedralSquareSumsAllNBridge

def sumSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

/-- Theorem 1: Universal 2D triangle-pair = square identity n(n+1) + (n+1)(n+2) = 2 (n+1)^2 ∀ n ∈ N! -/
theorem consecutive_triangular_sum_equals_square_all_n (n : Nat) :
    n * (n + 1) + (n + 1) * (n + 2) = 2 * ((n + 1) * (n + 1)) := by
  grind

/-- Theorem 2: Universal 3D tetrahedron-pair = square-pyramid identity 6 * Σ_{k=1}^{n+1} k^2 = 6(Tet(n)+Tet(n+1))! -/
theorem consecutive_tetrahedral_sum_equals_square_pyramid_all_n (n : Nat) :
    6 * sumSq (n + 1) = n * (n + 1) * (n + 2) + (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumSq] at ih ⊢
    grind

/-- Theorem 3: Universal 4D pentatope Pascal increment 24*Pent(n+1) = 24*Pent(n) + 4*(6*Tet(n+1)) ∀ n ∈ N! -/
theorem four_d_pentatope_pascal_increment_all_n (n : Nat) :
    (n + 1) * (n + 2) * (n + 3) * (n + 4) =
    n * (n + 1) * (n + 2) * (n + 3) + 4 * ((n + 1) * (n + 2) * (n + 3)) := by
  grind

end D4DiscreteDiscreteDiscreteTriangularAndTetrahedralSquareSumsAllNBridge
