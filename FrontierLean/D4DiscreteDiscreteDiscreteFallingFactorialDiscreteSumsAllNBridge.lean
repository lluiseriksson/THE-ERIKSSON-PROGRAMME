/-
  D4DiscreteDiscreteDiscreteFallingFactorialDiscreteSumsAllNBridge.lean
  Constructive Flagship Bridge #737 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Falling-Factorial Discrete Integral Laws (Constructive Induction):
  - Degree-2 discrete integral: 3 * Σ_{k=0}^{n-1} k*(k+1) = (n-1)*n*(n+1), i.e., 3 * Σ_{k=1}^n k*(k+1) = n*(n+1)*(n+2)!
  - Degree-3 discrete integral: 4 * Σ_{k=1}^n k*(k+1)*(k+2) = n*(n+1)*(n+2)*(n+3)!
  - Degree-4 discrete integral: 5 * Σ_{k=1}^n k*(k+1)*(k+2)*(k+3) = n*(n+1)*(n+2)*(n+3)*(n+4)!
-/

namespace D4DiscreteDiscreteDiscreteFallingFactorialDiscreteSumsAllNBridge

def sumFall2 : Nat → Nat
  | 0 => 0
  | n + 1 => sumFall2 n + (n + 1) * (n + 2)

def sumFall3 : Nat → Nat
  | 0 => 0
  | n + 1 => sumFall3 n + (n + 1) * (n + 2) * (n + 3)

def sumFall4 : Nat → Nat
  | 0 => 0
  | n + 1 => sumFall4 n + (n + 1) * (n + 2) * (n + 3) * (n + 4)

/-- Theorem 1: Universal degree-2 falling-factorial sum 3 * Σ_{k=1}^n k(k+1) = n(n+1)(n+2) ∀ n ∈ N! -/
theorem falling_factorial_deg2_sum_all_n (n : Nat) :
    3 * sumFall2 n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumFall2]; grind

/-- Theorem 2: Universal degree-3 falling-factorial sum 4 * Σ_{k=1}^n k(k+1)(k+2) = n(n+1)(n+2)(n+3) ∀ n ∈ N! -/
theorem falling_factorial_deg3_sum_all_n (n : Nat) :
    4 * sumFall3 n = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumFall3]; grind

/-- Theorem 3: Universal degree-4 falling-factorial sum 5 * Σ_{k=1}^n k(k+1)(k+2)(k+3) = n(n+1)(n+2)(n+3)(n+4)! -/
theorem falling_factorial_deg4_sum_all_n (n : Nat) :
    5 * sumFall4 n = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumFall4]; grind

end D4DiscreteDiscreteDiscreteFallingFactorialDiscreteSumsAllNBridge
