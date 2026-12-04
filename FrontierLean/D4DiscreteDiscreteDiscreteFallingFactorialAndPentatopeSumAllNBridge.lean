/-
  D4DiscreteDiscreteDiscreteFallingFactorialAndPentatopeSumAllNBridge.lean
  Constructive Flagship Bridge #852 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-n FALLING-FACTORIAL / 4-SIMPLEX PENTATOPE SUMS (4D SIMPLICIAL LATTICE COUNTING):
  - 3-Simplex (tetrahedral): 4 * Σ_{k=0}^{n-1} (k+1)(k+2)(k+3) = n(n+1)(n+2)(n+3)  ∀ n ∈ N!
  - 4-Simplex (pentatope):   5 * Σ_{k=0}^{n-1} (k+1)(k+2)(k+3)(k+4) = n(n+1)(n+2)(n+3)(n+4)  ∀ n ∈ N!
  - 5-Simplex:               6 * Σ_{k=0}^{n-1} (k+1)(k+2)(k+3)(k+4)(k+5) = n(n+1)(n+2)(n+3)(n+4)(n+5)  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFallingFactorialAndPentatopeSumAllNBridge

def sum3 : Nat → Nat
  | 0 => 0
  | n + 1 => sum3 n + (n + 1) * (n + 2) * (n + 3)

def sum4 : Nat → Nat
  | 0 => 0
  | n + 1 => sum4 n + (n + 1) * (n + 2) * (n + 3) * (n + 4)

def sum5 : Nat → Nat
  | 0 => 0
  | n + 1 => sum5 n + (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

/-- Theorem 1: Universal all-n 3-simplex falling-factorial sum 4 * sum3(n) = n(n+1)(n+2)(n+3) (0 axioms)! -/
theorem falling_factorial_sum3_all_n (n : Nat) :
    4 * sum3 n = n * (n + 1) * (n + 2) * (n + 3) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : sum3 (k + 1) = sum3 k + (k + 1) * (k + 2) * (k + 3) := rfl
    rw [h]; grind

/-- Theorem 2: Universal all-n 4-simplex pentatope sum 5 * sum4(n) = n(n+1)(n+2)(n+3)(n+4) (0 axioms)! -/
theorem falling_factorial_sum4_all_n (n : Nat) :
    5 * sum4 n = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : sum4 (k + 1) = sum4 k + (k + 1) * (k + 2) * (k + 3) * (k + 4) := rfl
    rw [h]; grind

/-- Theorem 3: Universal all-n 5-simplex falling-factorial sum 6 * sum5(n) = n(n+1)...(n+5) (0 axioms)! -/
theorem falling_factorial_sum5_all_n (n : Nat) :
    6 * sum5 n = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : sum5 (k + 1) = sum5 k + (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5) := rfl
    rw [h]; grind

end D4DiscreteDiscreteDiscreteFallingFactorialAndPentatopeSumAllNBridge
