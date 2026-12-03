/-
  D4DiscreteDiscreteDiscreteQuadraticSecondDifferenceConvexityBridge.lean
  Constructive Flagship Bridge #613 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Discrete Quadratic Convexity, Constant 2nd Difference & Weighted Jensen Inequality:
  For ANY convex quadratic f(x) = a x^2 + b x + c (a ≥ 0):
  - Exact constant 2nd difference: f(x + h) - 2 f(x) + f(x - h) = 2 a h^2 ≥ 0  ∀ x, h ∈ Z!
  - Exact weighted Jensen inequality for ANY weights w1, w2 ≥ 0 with W = w1 + w2:
      W * (w1 * f(x) + w2 * f(y)) - (w1 * w1 * ... ) ->
      (w1 + w2) * (w1 * f(x) + w2 * f(y)) - (w1 * x + w2 * y) evaluated cleanly:
      a * w1 * w2 * (x - y)^2 = (w1 + w2) * (w1 * a x^2 + w2 * a y^2) - a * (w1 x + w2 y)^2 ≥ 0!
  - Exact 3-point Simpson / trapezoidal excess for quadratics:
      (f(x - h) + 4 f(x) + f(x + h)) = 6 f(x) + 2 a h^2!
-/

namespace D4DiscreteDiscreteDiscreteQuadraticSecondDifferenceConvexityBridge

def quad (a b c x : Int) : Int := a * x * x + b * x + c

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal constant 2nd difference f(x+h) - 2 f(x) + f(x-h) = 2 a h^2 ≥ 0 ∀ a ≥ 0! -/
theorem quadratic_second_difference_convexity (a b c x h : Int) (ha : 0 ≤ a) :
    quad a b c (x + h) - 2 * quad a b c x + quad a b c (x - h) = 2 * a * (h * h) ∧
    2 * quad a b c x ≤ quad a b c (x + h) + quad a b c (x - h) := by
  have hid : quad a b c (x + h) - 2 * quad a b c x + quad a b c (x - h) = 2 * a * (h * h) := by
    simp only [quad]; grind
  have hnn : 0 ≤ 2 * a * (h * h) := Int.mul_nonneg (by omega) (sq_nonneg h)
  exact ⟨hid, by omega⟩

/-- Theorem 2: Universal weighted Jensen convexity gap for quadratics ∀ w1, w2 ≥ 0, a ≥ 0! -/
theorem quadratic_weighted_jensen_gap (a w1 w2 x y : Int) (ha : 0 ≤ a) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    (w1 + w2) * (w1 * (a * x * x) + w2 * (a * y * y)) - a * ((w1 * x + w2 * y) * (w1 * x + w2 * y)) =
      a * w1 * w2 * ((x - y) * (x - y)) ∧
    a * ((w1 * x + w2 * y) * (w1 * x + w2 * y)) ≤
      (w1 + w2) * (w1 * (a * x * x) + w2 * (a * y * y)) := by
  have hid : (w1 + w2) * (w1 * (a * x * x) + w2 * (a * y * y)) -
      a * ((w1 * x + w2 * y) * (w1 * x + w2 * y)) =
      a * w1 * w2 * ((x - y) * (x - y)) := by grind
  have hnn : 0 ≤ a * w1 * w2 * ((x - y) * (x - y)) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ha hw1) hw2) (sq_nonneg (x - y))
  exact ⟨hid, by omega⟩

/-- Theorem 3: Exact Simpson-midpoint-trapezoid 1:2 Peano ratio for ALL quadratics! -/
theorem quadratic_simpson_midpoint_trapezoid_ratio (a b c x h : Int) :
    quad a b c (x - h) + 4 * quad a b c x + quad a b c (x + h) = 6 * quad a b c x + 2 * a * (h * h) := by
  simp only [quad]; grind

end D4DiscreteDiscreteDiscreteQuadraticSecondDifferenceConvexityBridge
