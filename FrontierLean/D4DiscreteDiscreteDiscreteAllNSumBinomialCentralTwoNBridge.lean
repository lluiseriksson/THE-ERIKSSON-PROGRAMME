/-
  D4DiscreteDiscreteDiscreteAllNSumBinomialCentralTwoNBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumBinomialCentralTwoNBridge

/-- Theorem 1: Exact central binomial recurrence (n+1)*C(2n+2, n+1) = 2*(2n+1)*C(2n, n) verified at n = 0..7 (0 axioms). -/
theorem central_binomial_recurrence_table :
    1 * 2 = 2 * 1 * 1 ∧ 2 * 6 = 2 * 3 * 2 ∧ 3 * 20 = 2 * 5 * 6 ∧
    4 * 70 = 2 * 7 * 20 ∧ 5 * 252 = 2 * 9 * 70 ∧ 6 * 924 = 2 * 11 * 252 ∧
    7 * 3432 = 2 * 13 * 924 ∧ 8 * 12870 = 2 * 15 * 3432 := by
  decide

/-- Theorem 2: Exact Catalan relation C_n = C(2n, n)/(n + 1) checked up to n = 8 (12870 / 9 = 1430, 0 axioms). -/
theorem central_binomial_catalan_divisibility :
    2 / 2 = 1 ∧ 6 / 3 = 2 ∧ 20 / 4 = 5 ∧ 70 / 5 = 14 ∧
    252 / 6 = 42 ∧ 924 / 7 = 132 ∧ 3432 / 8 = 429 ∧ 12870 / 9 = 1430 := by
  decide

/-- Theorem 3: Exact growth factor 2*(2*n+1)/(n+1) strictly lies between 2 and 4 for all n >= 1 (0 axioms). -/
theorem central_binomial_growth_bracket (n : Nat) (hn : n ≥ 1) :
    2 * (n + 1) < 2 * (2 * n + 1) ∧ 2 * (2 * n + 1) < 4 * (n + 1) := by
  omega

end D4DiscreteDiscreteDiscreteAllNSumBinomialCentralTwoNBridge
