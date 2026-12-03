/-
  D4DiscreteDiscreteDiscreteBinomialQuarticParitySplitBridge.lean
  Constructive Flagship Bridge #663 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Exact Binomial Parity Splits (Lattice Perturbative Even/Odd Field-Strength Expansions):
  For ANY a, b ∈ Z:
  - Cubic parity split:   (a + b)^3 + (a - b)^3 = 2 a (a^2 + 3 b^2)  &  (a + b)^3 - (a - b)^3 = 2 b (3 a^2 + b^2)!
  - Quartic parity split: (a + b)^4 + (a - b)^4 = 2 (a^4 + 6 a^2 b^2 + b^4)  &  (a + b)^4 - (a - b)^4 = 8 a b (a^2 + b^2)!
  - Quintic parity split: (a + b)^5 + (a - b)^5 = 2 a (a^4 + 10 a^2 b^2 + 5 b^4)!
-/

namespace D4DiscreteDiscreteDiscreteBinomialQuarticParitySplitBridge

/-- Theorem 1: Universal cubic binomial even/odd parity split ∀ a, b ∈ Z! -/
theorem cubic_binomial_parity_split (a b : Int) :
    (a + b)^3 + (a - b)^3 = 2 * a * (a^2 + 3 * b^2) ∧
    (a + b)^3 - (a - b)^3 = 2 * b * (3 * a^2 + b^2) := by
  refine ⟨by grind, by grind⟩

/-- Theorem 2: Universal quartic binomial even/odd parity split ∀ a, b ∈ Z! -/
theorem quartic_binomial_parity_split (a b : Int) :
    (a + b)^4 + (a - b)^4 = 2 * (a^4 + 6 * a^2 * b^2 + b^4) ∧
    (a + b)^4 - (a - b)^4 = 8 * a * b * (a^2 + b^2) := by
  refine ⟨by grind, by grind⟩

/-- Theorem 3: Universal quintic binomial even/odd parity split ∀ a, b ∈ Z! -/
theorem quintic_binomial_parity_split (a b : Int) :
    (a + b)^5 + (a - b)^5 = 2 * a * (a^4 + 10 * a^2 * b^2 + 5 * b^4) ∧
    (a + b)^5 - (a - b)^5 = 2 * b * (5 * a^4 + 10 * a^2 * b^2 + b^4) := by
  refine ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteBinomialQuarticParitySplitBridge
