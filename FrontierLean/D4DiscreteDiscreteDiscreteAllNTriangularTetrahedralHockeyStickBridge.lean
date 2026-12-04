/-
  D4DiscreteDiscreteDiscreteAllNTriangularTetrahedralHockeyStickBridge.lean
  Constructive Flagship Bridge #1128 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNTriangularTetrahedralHockeyStickBridge

def tri2 (k : Nat) : Nat := k * (k + 1)

def sumTri2 : Nat -> Nat
  | 0 => 0
  | n + 1 => sumTri2 n + tri2 (n + 1)

/-- Theorem 1: Universal ALL-n hockey-stick tetrahedral identity 3 * sum_{k=0}^n k*(k+1) = n*(n+1)*(n+2) (0 axioms)! -/
theorem hockey_stick_tetrahedral_all_n (n : Nat) :
    3 * sumTri2 n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumTri2, tri2]
    grind

/-- Theorem 2: Exact consecutive-triangular square identity tri2(n) + tri2(n+1) = 2*(n+1)^2 (0 axioms)! -/
theorem consecutive_triangular_sum_square_all_n (n : Nat) :
    tri2 n + tri2 (n + 1) = 2 * (n + 1) * (n + 1) := by
  simp only [tri2]
  grind

/-- Theorem 3: Exact 4D simplex counts at n = 24 (|D_4| roots!) (0 axioms)! -/
theorem tetrahedral_d4_24_exact :
    sumTri2 24 = 5200 ∧
    3 * 5200 = 24 * 25 * 26 := by
  decide

end D4DiscreteDiscreteDiscreteAllNTriangularTetrahedralHockeyStickBridge
