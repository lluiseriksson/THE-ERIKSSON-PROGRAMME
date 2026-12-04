/-
  D4DiscreteDiscreteDiscreteThreeVarCubicAMGMGaussFactorizationBridge.lean
  Constructive Flagship Bridge #767 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 3-Variable Cubic AM-GM Inequality via Exact Gauss Factorization (Zero-Axiom Constructive Algebra):
  - Exact identity: 2 * (a^3 + b^3 + c^3 - 3 a b c) = (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2)  ∀ a, b, c ∈ Z!
  - UNIVERSAL 3-VAR AM-GM: a + b + c ≥ 0 → 3 * a * b * c ≤ a^3 + b^3 + c^3  ∀ a, b, c ∈ Z!
  - Exact equality condition: a = b = c → a^3 + b^3 + c^3 = 3 a b c!
-/

namespace D4DiscreteDiscreteDiscreteThreeVarCubicAMGMGaussFactorizationBridge

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal Gauss cubic identity 2*(a^3+b^3+c^3-3abc) = (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2)! -/
theorem gauss_cubic_amgm_factorization_all (a b c : Int) :
    2 * (a * a * a + b * b * b + c * c * c - 3 * a * b * c) =
    (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
  grind

/-- Theorem 2: UNIVERSAL 3-VARIABLE AM-GM INEQUALITY a + b + c ≥ 0 → 3 a b c ≤ a^3 + b^3 + c^3! -/
theorem three_var_cubic_amgm_all_nonneg_sum (a b c : Int) (hsum : 0 ≤ a + b + c) :
    3 * a * b * c ≤ a * a * a + b * b * b + c * c * c := by
  have h1 := sq_nonneg (a - b); have h2 := sq_nonneg (b - c); have h3 := sq_nonneg (c - a)
  have hsq : 0 ≤ (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by omega
  have hprod := Int.mul_nonneg hsum hsq
  have hfac := gauss_cubic_amgm_factorization_all a b c
  omega

/-- Theorem 3: Universal 3-variable Schur-quadratic corollary ab + bc + ca ≤ a^2 + b^2 + c^2 ∀ a, b, c ∈ Z! -/
theorem three_var_pair_product_le_sum_squares_all (a b c : Int) :
    a * b + b * c + c * a ≤ a * a + b * b + c * c := by
  have h1 := sq_nonneg (a - b); have h2 := sq_nonneg (b - c); have h3 := sq_nonneg (c - a)
  grind

end D4DiscreteDiscreteDiscreteThreeVarCubicAMGMGaussFactorizationBridge
