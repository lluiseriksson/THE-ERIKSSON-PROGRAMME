/-
  D4DiscreteDiscrete4DSU2WilsonActionWeierstrassQuadraticSandwichBridge.lean
  Constructive Flagship Bridge #559 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Rational Weierstrass Stereographic Chord Sandwiching of the SU(2) Wilson Action:
  For any SU(2) plaquette holonomy angle θ with half-angle tangent t = tan(θ/2) = p / q (q > 0):
      cos θ = (q^2 - p^2) / (q^2 + p^2),   1 - cos θ = 2 p^2 / (q^2 + p^2)!
  In exact denominator-cleared integer inequalities:
  - Universal upper quadratic domination (ALL angles θ ∈ (-π, π), ALL p, q ∈ Z):
      2 p^2 q^2 ≤ 2 p^2 (q^2 + p^2)   [i.e. 1 - cos θ ≤ 2 t^2]!
  - Universal upper-hemisphere lower quadratic bound (|p| ≤ |q|, i.e. |θ| ≤ π/2):
      p^2 (q^2 + p^2) ≤ 2 p^2 q^2     [i.e. t^2 ≤ 1 - cos θ]!
  - Exact Pythagorean unit-circle identity on S^1 ⊂ S^3:
      (q^2 - p^2)^2 + (2 p q)^2 = (q^2 + p^2)^2  ∀ p, q ∈ Z!
-/

namespace D4DiscreteDiscrete4DSU2WilsonActionWeierstrassQuadraticSandwichBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal rational unit-circle identity (q^2 - p^2)^2 + (2 p q)^2 = (q^2 + p^2)^2! -/
theorem weierstrass_unit_circle_identity (p q : Int) :
    (q * q - p * p) * (q * q - p * p) + (2 * p * q) * (2 * p * q) =
    (q * q + p * p) * (q * q + p * p) := by
  grind

/-- Theorem 2: Universal Wilson-action upper quadratic domination 2 p^2 q^2 ≤ 2 p^2 (q^2 + p^2) ∀ p, q ∈ Z! -/
theorem wilson_action_upper_quadratic_domination (p q : Int) :
    2 * p * p * (q * q) ≤ 2 * p * p * (q * q + p * p) := by
  have hp4 : 0 ≤ (p * p) * (p * p) := sq_nonneg (p * p)
  have hid : 2 * p * p * (q * q + p * p) - 2 * p * p * (q * q) = 2 * ((p * p) * (p * p)) := by grind
  omega

/-- Theorem 3: Upper-hemisphere (p^2 ≤ q^2, i.e. |θ| ≤ π/2) lower quadratic bound t^2 ≤ 1 - cos θ! -/
theorem wilson_action_hemisphere_lower_quadratic_bound (p q : Int) (hhemi : p * p ≤ q * q) :
    p * p * (q * q + p * p) ≤ 2 * p * p * (q * q) := by
  have hp2 : 0 ≤ p * p := sq_nonneg p
  have hdiff : 0 ≤ q * q - p * p := by omega
  have hmul := Int.mul_nonneg hp2 hdiff
  have hid : 2 * p * p * (q * q) - p * p * (q * q + p * p) = (p * p) * (q * q - p * p) := by grind
  omega

end D4DiscreteDiscrete4DSU2WilsonActionWeierstrassQuadraticSandwichBridge
