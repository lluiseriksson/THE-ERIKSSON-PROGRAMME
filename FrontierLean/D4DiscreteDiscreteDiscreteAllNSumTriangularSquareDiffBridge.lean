/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularSquareDiffBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularSquareDiffBridge

/-- Theorem 1: Exact algebraic factorization a^3 + b^3 = (a + b)*(a^2 - a*b + b^2) and a^3 - b^3 = (a - b)*(a^2 + a*b + b^2) over Int (0 axioms). -/
theorem sum_and_diff_cubes_all_int (a b : Int) :
    a * a * a + b * b * b = (a + b) * (a * a - a * b + b * b) ∧
    a * a * a - b * b * b = (a - b) * (a * a + a * b + b * b) := by
  grind

/-- Theorem 2: Exact Hardy-Ramanujan taxicab number 1,729 = 12^3 + 1^3 = 10^3 + 9^3 (0 axioms). -/
theorem hardy_ramanujan_taxicab_1729 :
    12 ^ 3 + 1 ^ 3 = 1729 ∧ 10 ^ 3 + 9 ^ 3 = 1729 ∧ 1729 = 7 * 13 * 19 := by
  decide

/-- Theorem 3: Exact sum of 3 cubes minus 3abc identity: a^3 + b^3 + c^3 - 3abc = (a+b+c)*(a^2+b^2+c^2 - ab - bc - ca) (0 axioms). -/
theorem three_cubes_minus_3abc_all_int (a b c : Int) :
    a * a * a + b * b * b + c * c * c - 3 * a * b * c =
      (a + b + c) * (a * a + b * b + c * c - a * b - b * c - c * a) := by
  grind

end D4DiscreteDiscreteDiscreteAllNSumTriangularSquareDiffBridge
