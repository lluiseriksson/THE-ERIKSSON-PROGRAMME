/-
  D4DiscreteDiscreteDiscreteFourVarQuarticAMGMUnconstrainedBridge.lean
  Constructive Flagship Bridge #777 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Unconstrained 4-Variable Quartic AM-GM Inequality (ALL a, b, c, d ∈ Z, NO sign assumption!):
  - Exact sum-of-squares decomposition:
      2 * (a^4 + b^4 + c^4 + d^4 - 4 a b c d) = 2*(a^2 - b^2)^2 + 2*(c^2 - d^2)^2 + 4*(a*b - c*d)^2 ≥ 0!
  - UNIVERSAL 4-VAR AM-GM: 4 * a * b * c * d ≤ a^4 + b^4 + c^4 + d^4  AND  -4 * a * b * c * d ≤ a^4 + b^4 + c^4 + d^4!
-/

namespace D4DiscreteDiscreteDiscreteFourVarQuarticAMGMUnconstrainedBridge

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal SOS decomposition a^4+b^4+c^4+d^4 - 4abcd = (a^2-b^2)^2 + (c^2-d^2)^2 + 2*(ab-cd)^2! -/
theorem four_var_quartic_amgm_sos_identity (a b c d : Int) :
    a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 - 4 * a * b * c * d =
    (a * a - b * b) * (a * a - b * b) + (c * c - d * d) * (c * c - d * d) +
    2 * ((a * b - c * d) * (a * b - c * d)) := by
  grind

/-- Theorem 2: UNIVERSAL 4-VARIABLE QUARTIC AM-GM 4 a b c d ≤ a^4 + b^4 + c^4 + d^4 ∀ a, b, c, d ∈ Z! -/
theorem four_var_quartic_amgm_all_int (a b c d : Int) :
    4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  have h1 := sq_nonneg (a * a - b * b)
  have h2 := sq_nonneg (c * c - d * d)
  have h3 := sq_nonneg (a * b - c * d)
  have h := four_var_quartic_amgm_sos_identity a b c d
  omega

/-- Theorem 3: Universal signed-magnitude 4-variable quartic bound -4 a b c d ≤ a^4 + b^4 + c^4 + d^4! -/
theorem four_var_quartic_amgm_neg_all_int (a b c d : Int) :
    -4 * a * b * c * d ≤ a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 := by
  have h := four_var_quartic_amgm_all_int (-a) b c d
  grind

end D4DiscreteDiscreteDiscreteFourVarQuarticAMGMUnconstrainedBridge
