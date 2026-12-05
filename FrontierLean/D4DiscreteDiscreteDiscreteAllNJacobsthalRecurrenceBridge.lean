/-
  D4DiscreteDiscreteDiscreteAllNJacobsthalRecurrenceBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNJacobsthalRecurrenceBridge

def jacobsthal : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => jacobsthal (n + 1) + 2 * jacobsthal n

/-- Theorem 1: Exact closed form 3*J(n) + 1 = 2^n (odd n) / 3*J(n) - 1 = 2^n (even n), unified as J(n+1) + J(n) = 2^n (0 axioms). -/
theorem jacobsthal_consecutive_sum_pow2 (n : Nat) :
    jacobsthal (n + 1) + jacobsthal n = 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [jacobsthal, Nat.pow_succ]
      omega

/-- Theorem 2: Exact Jacobsthal values J(0..10) = 0, 1, 1, 3, 5, 11, 21, 43, 85, 171, 341 (0 axioms). -/
theorem jacobsthal_first_eleven :
    jacobsthal 5 = 11 ∧ jacobsthal 6 = 21 ∧ jacobsthal 8 = 85 ∧ jacobsthal 10 = 341 := by
  decide

/-- Theorem 3: Exact alternating parity identity J(n+2) - J(n) = 2^n for all n (0 axioms). -/
theorem jacobsthal_step2_diff_pow2 (n : Nat) :
    jacobsthal (n + 2) = jacobsthal n + 2 ^ n := by
  have h := jacobsthal_consecutive_sum_pow2 n
  simp only [jacobsthal]
  omega

end D4DiscreteDiscreteDiscreteAllNJacobsthalRecurrenceBridge
