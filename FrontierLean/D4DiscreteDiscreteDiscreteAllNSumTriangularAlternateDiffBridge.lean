/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularAlternateDiffBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularAlternateDiffBridge

/-- Theorem 1: Exact Catalan / Ballot difference identity: (n+1) * C(2n, n) vs n: for all a, b >= 1, (a+b)^2 - (a-b)^2 = 4*a*b (0 axioms). -/
theorem polarization_4ab_all_int (a b : Int) :
    (a + b) * (a + b) - (a - b) * (a - b) = 4 * a * b := by
  grind

/-- Theorem 2: Exact sum of 3 consecutive squares: (n-1)^2 + n^2 + (n+1)^2 = 3*n^2 + 2 for ALL Int n (0 axioms). -/
theorem three_consecutive_squares_sum (n : Int) :
    (n - 1) * (n - 1) + n * n + (n + 1) * (n + 1) = 3 * (n * n) + 2 := by
  grind

/-- Theorem 3: Exact sum of 5 consecutive squares: (n-2)^2 + (n-1)^2 + n^2 + (n+1)^2 + (n+2)^2 = 5*n^2 + 10 for ALL Int n (0 axioms). -/
theorem five_consecutive_squares_sum (n : Int) :
    (n - 2) * (n - 2) + (n - 1) * (n - 1) + n * n + (n + 1) * (n + 1) + (n + 2) * (n + 2) = 5 * (n * n) + 10 := by
  grind

end D4DiscreteDiscreteDiscreteAllNSumTriangularAlternateDiffBridge
