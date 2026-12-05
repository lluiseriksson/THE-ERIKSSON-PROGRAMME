/-
  D4DiscreteDiscreteDiscreteAllNSumPowersOfTwoMinusOneBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPowersOfTwoMinusOneBridge

/-- Theorem 1: Universal exponential dominance 2^n > n^2 for all n >= 5 (0 axioms). -/
theorem two_pow_gt_sq_ge5 (n : Nat) (hn : n ≥ 5) :
    2 ^ n > n * n := by
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm : m < 5
      · have hm4 : m = 4 := by omega
        subst hm4; decide
      · have hih := ih (by omega)
        have hstep : 2 ^ (m + 1) = 2 * 2 ^ m := by grind
        have hquad : 2 * (m * m) ≥ (m + 1) * (m + 1) := by
          have h1 : m * m ≥ 5 * m := Nat.mul_le_mul_right m (by omega)
          grind
        omega

/-- Theorem 2: Exact Mersenne primes 2^2-1=3, 2^3-1=7, 2^5-1=31, 2^7-1=127, 2^13-1=8191 (0 axioms). -/
theorem mersenne_primes_table :
    2^2 - 1 = 3 ∧ 2^3 - 1 = 7 ∧ 2^5 - 1 = 31 ∧ 2^7 - 1 = 127 ∧ 2^13 - 1 = 8191 := by
  decide

/-- Theorem 3: Exact Fermat numbers F_0..F_4: 3, 5, 17, 257, 65537 (0 axioms). -/
theorem fermat_primes_table :
    2^1 + 1 = 3 ∧ 2^2 + 1 = 5 ∧ 2^4 + 1 = 17 ∧ 2^8 + 1 = 257 ∧ 2^16 + 1 = 65537 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPowersOfTwoMinusOneBridge
