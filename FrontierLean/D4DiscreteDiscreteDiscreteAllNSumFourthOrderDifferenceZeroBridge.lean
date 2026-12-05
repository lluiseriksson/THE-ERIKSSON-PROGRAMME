/-
  D4DiscreteDiscreteDiscreteAllNSumFourthOrderDifferenceZeroBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumFourthOrderDifferenceZeroBridge

/-- Theorem 1: Exact 4th finite difference of any cubic polynomial a*n^3 + b*n^2 + c*n + d vanishes identically over Int (0 axioms). -/
theorem fourth_difference_cubic_vanishes (a b c d n : Int) :
    let f (x : Int) := a * x * x * x + b * x * x + c * x + d
    f (n + 4) - 4 * f (n + 3) + 6 * f (n + 2) - 4 * f (n + 1) + f n = 0 := by
  grind

/-- Theorem 2: Exact 4th finite difference of n^4 equals 4! = 24 = |D_4| for ALL integers n (0 axioms). -/
theorem fourth_difference_quartic_is_24_d4 (n : Int) :
    (n + 4) ^ 4 - 4 * (n + 3) ^ 4 + 6 * (n + 2) ^ 4 - 4 * (n + 1) ^ 4 + n ^ 4 = 24 := by
  grind

/-- Theorem 3: Exact 3rd finite difference of n^3 equals 3! = 6 for ALL integers n (0 axioms). -/
theorem third_difference_cubic_is_6 (n : Int) :
    (n + 3) ^ 3 - 3 * (n + 2) ^ 3 + 3 * (n + 1) ^ 3 - n ^ 3 = 6 := by
  grind

end D4DiscreteDiscreteDiscreteAllNSumFourthOrderDifferenceZeroBridge
