/-
  D4DiscreteDiscreteDiscreteBrahmaguptaLagrangeBilinearYoungBoundBridge.lean
  Constructive Flagship Bridge #797 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-Variable Brahmagupta-Lagrange Bilinear Identity & Sharp Young-AM-GM Bounds:
  - Exact identity: (a^2 + b^2)*(c^2 + d^2) = (a c + b d)^2 + (a d - b c)^2  ∀ a, b, c, d ∈ Z!
  - Exact dual form: (a^2 + b^2)*(c^2 + d^2) = (a c - b d)^2 + (a d + b c)^2  ∀ a, b, c, d ∈ Z!
  - Universal sharp bilinear Young bound: 2 * (a c + b d) ≤ a^2 + b^2 + c^2 + d^2  ∀ a, b, c, d ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteBrahmaguptaLagrangeBilinearYoungBoundBridge

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal dual Brahmagupta-Lagrange identities for ALL a, b, c, d ∈ Z! -/
theorem brahmagupta_lagrange_dual_identities_all (a b c d : Int) :
    (a * a + b * b) * (c * c + d * d) = (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) ∧
    (a * a + b * b) * (c * c + d * d) = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by
  constructor <;> grind

/-- Theorem 2: Universal 2D Cauchy-Schwarz (a c + b d)^2 ≤ (a^2 + b^2)*(c^2 + d^2)! -/
theorem cauchy_schwarz_2d_exact_all (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by
  have h := (brahmagupta_lagrange_dual_identities_all a b c d).1
  have hnn := sq_nonneg (a * d - b * c)
  omega

/-- Theorem 3: Universal bilinear Young bound ±2*(a c + b d) ≤ a^2 + b^2 + c^2 + d^2 ∀ a, b, c, d ∈ Z! -/
theorem bilinear_young_signed_bound_all (a b c d : Int) :
    2 * (a * c + b * d) ≤ a * a + b * b + c * c + d * d ∧
    -2 * (a * c + b * d) ≤ a * a + b * b + c * c + d * d := by
  have h1 := sq_nonneg (a - c); have h2 := sq_nonneg (b - d)
  have h3 := sq_nonneg (a + c); have h4 := sq_nonneg (b + d)
  constructor <;> grind

end D4DiscreteDiscreteDiscreteBrahmaguptaLagrangeBilinearYoungBoundBridge
