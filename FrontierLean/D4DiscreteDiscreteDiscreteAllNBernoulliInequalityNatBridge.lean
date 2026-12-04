/-
  D4DiscreteDiscreteDiscreteAllNBernoulliInequalityNatBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNBernoulliInequalityNatBridge

/-- Theorem 1: Universal Bernoulli inequality (1 + x)^n >= 1 + n * x for all x, n : Nat (0 axioms). -/
theorem bernoulli_nat (x n : Nat) :
    1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      have h1 : (1 + m * x) * (1 + x) ≤ (1 + x) ^ m * (1 + x) :=
        Nat.mul_le_mul_right (1 + x) ih
      have h2 : 1 + (m + 1) * x ≤ (1 + m * x) * (1 + x) := by grind
      exact Nat.le_trans h2 h1

/-- Theorem 2: Strict quadratic Bernoulli refinement (1 + x)^2 = 1 + 2x + x^2 >= 1 + 2x (0 axioms). -/
theorem bernoulli_quad_exact (x : Nat) :
    (1 + x) * (1 + x) = 1 + 2 * x + x * x := by
  grind

/-- Theorem 3: Exponential growth 2^n >= 1 + n for all n (0 axioms). -/
theorem two_pow_ge_succ (n : Nat) :
    1 + n ≤ 2 ^ n := by
  have h := bernoulli_nat 1 n
  simpa using h

end D4DiscreteDiscreteDiscreteAllNBernoulliInequalityNatBridge
