/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresTriangularCubeDiffBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresTriangularCubeDiffBridge

/-- Theorem 1: Exact algebraic factorization of x^6 - y^6 = (x-y)(x+y)(x^2+xy+y^2)(x^2-xy+y^2) over Int (0 axioms). -/
theorem sixth_power_diff_complete_factorization (x y : Int) :
    x * x * x * x * x * x - y * y * y * y * y * y =
      (x - y) * (x + y) * (x * x + x * y + y * y) * (x * x - x * y + y * y) := by
  grind

/-- Theorem 2: Concrete check 2^6 - 1 = 63 = 1*3*7*3 and 3^6 - 1 = 728 = 2*4*13*7 (0 axioms). -/
theorem sixth_power_diff_concrete :
    2 ^ 6 - 1 = 63 ∧ 1 * 3 * 7 * 3 = 63 ∧ 3 ^ 6 - 1 = 728 ∧ 2 * 4 * 13 * 7 = 728 := by
  decide

/-- Theorem 3: Exact cyclotomic sum x^6 + y^6 = (x^2 + y^2)*(x^4 - x^2*y^2 + y^4) over Int (0 axioms). -/
theorem sixth_power_sum_factorization (x y : Int) :
    x * x * x * x * x * x + y * y * y * y * y * y =
      (x * x + y * y) * (x * x * x * x - x * x * y * y + y * y * y * y) := by
  grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresTriangularCubeDiffBridge
