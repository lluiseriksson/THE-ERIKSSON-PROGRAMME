/-
  D4DiscreteDiscreteDiscreteSchurConvexityMajorization2VarBridge.lean
  Constructive Flagship Bridge #416 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2-Variable Karamata / Muirhead Majorization Theorem (Thermodynamic Entropy & Free Energy!):
  For ANY two pairs (a, b) and (c, d) with equal sum a + b = c + d and spread (c - d)^2 ≤ (a - b)^2:
  - Schur-convexity of x^2: c^2 + d^2 ≤ a^2 + b^2,
  - Schur-concavity of product x * y: a * b ≤ c * d,
  - Schur-convexity of x^4: c^4 + d^4 ≤ a^4 + b^4!
-/

namespace D4DiscreteDiscreteDiscreteSchurConvexityMajorization2VarBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact 2-variable Karamata majorization for x^2 (Schur-convex) & x*y (Schur-concave)! -/
theorem karamata_2var_quadratic_and_product (a b c d : Int)
    (hsum : a + b = c + d) (hmaj : (c - d) * (c - d) ≤ (a - b) * (a - b)) :
    c * c + d * d ≤ a * a + b * b ∧ a * b ≤ c * d := by
  have e1 : 2 * (a * a + b * b) = (a + b) * (a + b) + (a - b) * (a - b) := by grind
  have e2 : 2 * (c * c + d * d) = (c + d) * (c + d) + (c - d) * (c - d) := by grind
  have e3 : 4 * (a * b) = (a + b) * (a + b) - (a - b) * (a - b) := by grind
  have e4 : 4 * (c * d) = (c + d) * (c + d) - (c - d) * (c - d) := by grind
  rw [hsum] at e1 e3
  omega

/-- Theorem 2: Exact 2-variable Karamata majorization for x^4 (quartic Schur-convexity):
    8 (a^4 + b^4 - c^4 - d^4) = ((a-b)^2 - (c-d)^2) * (6 (c+d)^2 + (a-b)^2 + (c-d)^2) ≥ 0! -/
theorem karamata_2var_quartic_schur_convex (a b c d : Int)
    (hsum : a + b = c + d) (hmaj : (c - d) * (c - d) ≤ (a - b) * (a - b)) :
    c * c * c * c + d * d * d * d ≤ a * a * a * a + b * b * b * b := by
  have hid : 8 * (a * a * a * a + b * b * b * b - (c * c * c * c + d * d * d * d)) =
      ((a - b) * (a - b) - (c - d) * (c - d)) *
      (6 * ((c + d) * (c + d)) + (a - b) * (a - b) + (c - d) * (c - d)) := by
    grind
  have hd : 0 ≤ (a - b) * (a - b) - (c - d) * (c - d) := by omega
  have s1 := sq_nonneg (c + d)
  have s2 := sq_nonneg (a - b)
  have s3 := sq_nonneg (c - d)
  have hpos : 0 ≤ 6 * ((c + d) * (c + d)) + (a - b) * (a - b) + (c - d) * (c - d) := by omega
  have hmul := Int.mul_nonneg hd hpos
  omega

/-- Theorem 3: Exact symmetric minimum at equal split (c, c) (2 c = a + b):
    2 c^2 ≤ a^2 + b^2 and 2 c^4 ≤ a^4 + b^4! -/
theorem karamata_equal_split_minimum (a b c : Int) (h : a + b = 2 * c) :
    2 * (c * c) ≤ a * a + b * b ∧ 2 * (c * c * c * c) ≤ a * a * a * a + b * b * b * b := by
  have hsum : a + b = c + c := by omega
  have hmaj : (c - c) * (c - c) ≤ (a - b) * (a - b) := by
    have s := sq_nonneg (a - b); simp only [Int.sub_self, Int.mul_zero]; omega
  have hq := (karamata_2var_quadratic_and_product a b c c hsum hmaj).1
  have h4 := karamata_2var_quartic_schur_convex a b c c hsum hmaj
  omega

end D4DiscreteDiscreteDiscreteSchurConvexityMajorization2VarBridge
