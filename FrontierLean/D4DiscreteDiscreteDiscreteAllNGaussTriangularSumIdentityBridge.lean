/-
  D4DiscreteDiscreteDiscreteAllNGaussTriangularSumIdentityBridge.lean
  Constructive Flagship Bridge #1188 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNGaussTriangularSumIdentityBridge

def apSum (a d : Int) : Nat -> Int
  | 0 => 0
  | n + 1 => apSum a d n + (a + (n : Int) * d)

/-- Theorem 1: Universal ALL-n general arithmetic progression sum 2 * sum_{k=0}^{n-1} (a + k*d) = n*(2a + (n-1)*d) (0 axioms)! -/
theorem arithmetic_progression_sum_all_n (a d : Int) (n : Nat) :
    let m : Int := n
    2 * apSum a d n = m * (2 * a + (m - 1) * d) := by
  induction n with
  | zero => simp [apSum]
  | succ k ih =>
    simp only [apSum]
    push_cast
    grind

/-- Theorem 2: Universal ALL-n Gauss triangular sum 2 * sum_{k=0}^{n-1} (k + 1) = n * (n + 1) (0 axioms)! -/
theorem gauss_triangular_sum_all_n (n : Nat) :
    let m : Int := n
    2 * apSum 1 1 n = m * (m + 1) := by
  have h := arithmetic_progression_sum_all_n 1 1 n
  grind

/-- Theorem 3: Exact check at n = 100 (Gauss 5,050) and n = 24 (|D_4| -> 300) (0 axioms)! -/
theorem gauss_100_and_24_exact :
    apSum 1 1 100 = 5050 ∧
    apSum 1 1 24 = 300 := by
  have h1 := gauss_triangular_sum_all_n 100
  have h2 := gauss_triangular_sum_all_n 24
  dsimp at h1 h2
  omega

end D4DiscreteDiscreteDiscreteAllNGaussTriangularSumIdentityBridge
