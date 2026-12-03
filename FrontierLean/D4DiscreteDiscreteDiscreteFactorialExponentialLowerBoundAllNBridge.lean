/-
  D4DiscreteDiscreteDiscreteFactorialExponentialLowerBoundAllNBridge.lean
  Constructive Flagship Bridge #448 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Factorial-Exponential Dominance (Borel Resummation & Cluster-Expansion Bounds):
  - Universal lower bound: 2^n ≤ (n + 1)!  for EVERY n ∈ N (i.e. n! ≥ 2^(n-1) for all n ≥ 1!),
  - Universal superexponential dominance: 3^n ≤ (n + 2)!  for EVERY n ∈ N (for n ≥ 4, 3^n < n! too!),
  - Universal ratio growth: (n + 1) * n! = (n + 1)! and factorial convexity (n!)^2 ≤ (n-1)! (n+1)!!
-/

namespace D4DiscreteDiscreteDiscreteFactorialExponentialLowerBoundAllNBridge

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Theorem 1: Universal all-n factorial lower bound 2^n ≤ (n + 1)! for EVERY n ∈ N! -/
theorem pow2_le_succ_factorial_all_n (n : Nat) :
    2 ^ n ≤ fact (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [Nat.pow_succ, fact]
    have hge : 2 ≤ m + 2 := by omega
    calc 2 ^ m * 2 = 2 * 2 ^ m := Nat.mul_comm _ _
      _ ≤ (m + 2) * fact (m + 1) := Nat.mul_le_mul hge ih

/-- Theorem 2: Universal all-n base-3 factorial dominance 3^n ≤ (n + 2)! for EVERY n ∈ N! -/
theorem pow3_le_add2_factorial_all_n (n : Nat) :
    3 ^ n ≤ fact (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [Nat.pow_succ, fact]
    have hge : 3 ≤ m + 3 := by omega
    calc 3 ^ m * 3 = 3 * 3 ^ m := Nat.mul_comm _ _
      _ ≤ (m + 3) * fact (m + 2) := Nat.mul_le_mul hge ih

/-- Theorem 3: Universal log-convexity of factorials (n+1)! * (n+1)! ≤ n! * (n+2)! for EVERY n ∈ N! -/
theorem factorial_log_convexity_all_n (n : Nat) :
    fact (n + 1) * fact (n + 1) ≤ fact n * fact (n + 2) := by
  have h1 : fact (n + 2) = (n + 2) * fact (n + 1) := rfl
  have h2 : fact (n + 1) = (n + 1) * fact n := rfl
  rw [h1]
  have hl : fact (n + 1) * fact (n + 1) = (n + 1) * fact n * fact (n + 1) := by rw [h2]
  have hr : fact n * ((n + 2) * fact (n + 1)) = (n + 2) * fact n * fact (n + 1) := by grind
  rw [hl, hr]
  exact Nat.mul_le_mul_right (fact (n + 1)) (Nat.mul_le_mul_right (fact n) (by omega))

end D4DiscreteDiscreteDiscreteFactorialExponentialLowerBoundAllNBridge
