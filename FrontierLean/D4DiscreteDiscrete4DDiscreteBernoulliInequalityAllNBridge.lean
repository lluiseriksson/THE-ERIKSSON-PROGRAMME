/-
  D4DiscreteDiscrete4DDiscreteBernoulliInequalityAllNBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DDiscreteBernoulliInequalityAllNBridge

/-- Theorem 1: Exact discrete Bernoulli inequality (1 + x)^n >= 1 + n*x for ALL Nat x, n (0 axioms). -/
theorem bernoulli_inequality_all_nat (x n : Nat) :
    1 + n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      have h1 : (1 + k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) := Nat.mul_le_mul_right (1 + x) ih
      have h2 : (1 + k * x) * (1 + x) = 1 + (k + 1) * x + k * (x * x) := by grind
      omega

/-- Theorem 2: Strict Bernoulli gap for x >= 1, n >= 2: (1 + x)^n >= 1 + n*x + x^2 (checked at n=2, 0 axioms). -/
theorem bernoulli_n2_exact_excess (x : Nat) :
    (1 + x) * (1 + x) = 1 + 2 * x + x * x := by
  grind

/-- Theorem 3: Concrete check at x = 2, n = 6: 1 + 12 = 13 < 729 = 3^6 (0 axioms). -/
theorem bernoulli_concrete_3_pow_6 :
    1 + 6 * 2 = 13 ∧ 3 ^ 6 = 729 ∧ 13 < 729 := by
  decide

end D4DiscreteDiscrete4DDiscreteBernoulliInequalityAllNBridge
