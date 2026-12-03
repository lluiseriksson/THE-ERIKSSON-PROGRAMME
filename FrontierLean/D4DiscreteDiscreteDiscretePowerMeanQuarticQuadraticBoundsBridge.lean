/-
  D4DiscreteDiscreteDiscretePowerMeanQuarticQuadraticBoundsBridge.lean
  Constructive Flagship Bridge #486 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Elementary L^p Norm Equivalence Bounds (Balaban Banach-Space Norm Comparisons):
  - Exact 2-term quartic convexity: 8 (a^4 + b^4) - (a + b)^4 = (a - b)^2 * (7 a^2 + 10 a b + 7 b^2) ≥ 0 ∀ a, b ∈ Z,
  - Exact 4-term quadratic Cauchy-Schwarz: 4 (a^2 + b^2 + c^2 + d^2) - (a + b + c + d)^2 = Σ_{i<j} (x_i - x_j)^2 ≥ 0,
  - Exact 2-term cubic convexity for non-negative a, b ≥ 0: 4 (a^3 + b^3) - (a + b)^3 = 3 (a + b)(a - b)^2 ≥ 0!
-/

namespace D4DiscreteDiscreteDiscretePowerMeanQuarticQuadraticBoundsBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal quartic convexity (a + b)^4 ≤ 8 (a^4 + b^4) for ALL a, b ∈ Z (exact SOS!)! -/
theorem quartic_sum_le_eight_sum_fourth (a b : Int) :
    (a + b) * (a + b) * (a + b) * (a + b) ≤ 8 * (a * a * a * a + b * b * b * b) := by
  have hsos :
      2 * (8 * (a * a * a * a + b * b * b * b) - (a + b) * (a + b) * (a + b) * (a + b)) =
      (a - b) * (a - b) * (10 * ((a + b) * (a + b)) + 4 * (a * a + b * b)) := by
    grind
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (a + b)
  have h3 := sq_nonneg a
  have h4 := sq_nonneg b
  have hprod : 0 ≤ (a - b) * (a - b) * (10 * ((a + b) * (a + b)) + 4 * (a * a + b * b)) :=
    Int.mul_nonneg h1 (by omega)
  omega

/-- Theorem 2: Universal 4-variable quadratic mean bound (a+b+c+d)^2 ≤ 4(a^2+b^2+c^2+d^2) via 6-pair SOS! -/
theorem quad_mean_4var_sos (a b c d : Int) :
    4 * (a * a + b * b + c * c + d * d) - (a + b + c + d) * (a + b + c + d) =
      (a - b) * (a - b) + (a - c) * (a - c) + (a - d) * (a - d) +
      (b - c) * (b - c) + (b - d) * (b - d) + (c - d) * (c - d) ∧
    (a + b + c + d) * (a + b + c + d) ≤ 4 * (a * a + b * b + c * c + d * d) := by
  have hid :
      4 * (a * a + b * b + c * c + d * d) - (a + b + c + d) * (a + b + c + d) =
      (a - b) * (a - b) + (a - c) * (a - c) + (a - d) * (a - d) +
      (b - c) * (b - c) + (b - d) * (b - d) + (c - d) * (c - d) := by grind
  refine ⟨hid, ?_⟩
  have h1 := sq_nonneg (a - b); have h2 := sq_nonneg (a - c); have h3 := sq_nonneg (a - d)
  have h4 := sq_nonneg (b - c); have h5 := sq_nonneg (b - d); have h6 := sq_nonneg (c - d)
  omega

/-- Theorem 3: Universal cubic convexity (a + b)^3 ≤ 4 (a^3 + b^3) for all a, b ≥ 0! -/
theorem cubic_sum_le_four_sum_cubes (a b : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * (a * a * a + b * b * b) - (a + b) * (a + b) * (a + b) = 3 * (a + b) * ((a - b) * (a - b)) ∧
    (a + b) * (a + b) * (a + b) ≤ 4 * (a * a * a + b * b * b) := by
  have hid : 4 * (a * a * a + b * b * b) - (a + b) * (a + b) * (a + b) = 3 * (a + b) * ((a - b) * (a - b)) := by
    grind
  refine ⟨hid, ?_⟩
  have h1 : 0 ≤ 3 * (a + b) * ((a - b) * (a - b)) := Int.mul_nonneg (by omega) (sq_nonneg (a - b))
  omega

end D4DiscreteDiscreteDiscretePowerMeanQuarticQuadraticBoundsBridge
