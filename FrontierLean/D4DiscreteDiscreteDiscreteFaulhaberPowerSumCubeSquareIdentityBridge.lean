/-
  D4DiscreteDiscreteDiscreteFaulhaberPowerSumCubeSquareIdentityBridge.lean
  Constructive Flagship Bridge #413 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Faulhaber / Nicomachus Discrete Integration Formulas:
  - 2 * Σ_{k=0}^n k = n (n + 1) for EVERY n ∈ N,
  - 6 * Σ_{k=0}^n k^2 = n (n + 1) (2 n + 1) for EVERY n ∈ N,
  - NICOMACHUS'S THEOREM: 4 * Σ_{k=0}^n k^3 = (n (n + 1))^2 = (2 * Σ_{k=0}^n k)^2 for EVERY n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFaulhaberPowerSumCubeSquareIdentityBridge

def sum1 : Nat → Nat
  | 0 => 0
  | n + 1 => sum1 n + (n + 1)

def sum2 : Nat → Nat
  | 0 => 0
  | n + 1 => sum2 n + (n + 1) * (n + 1)

def sum3 : Nat → Nat
  | 0 => 0
  | n + 1 => sum3 n + (n + 1) * (n + 1) * (n + 1)

/-- Theorem 1: Universal Gauss sum 2 * Σ_{k=0}^n k = n (n + 1) for EVERY n ∈ N! -/
theorem faulhaber_sum1_all_n (n : Nat) :
    2 * sum1 n = n * (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sum1]; grind

/-- Theorem 2: Universal Faulhaber square sum 6 * Σ_{k=0}^n k^2 = n (n + 1) (2 n + 1) ∀ n ∈ N! -/
theorem faulhaber_sum2_all_n (n : Nat) :
    6 * sum2 n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sum2]; grind

/-- Theorem 3: Universal NICOMACHUS CUBE-SQUARE THEOREM 4 * Σ_{k=0}^n k^3 = (2 * Σ_{k=0}^n k)^2 ∀ n ∈ N! -/
theorem nicomachus_sum3_equals_sum1_squared_all_n (n : Nat) :
    4 * sum3 n = (n * (n + 1)) * (n * (n + 1)) ∧
    sum3 n = sum1 n * sum1 n := by
  have h4 : 4 * sum3 n = (n * (n + 1)) * (n * (n + 1)) := by
    induction n with
    | zero => decide
    | succ m ih => simp only [sum3]; grind
  have h1 := faulhaber_sum1_all_n n
  refine ⟨h4, ?_⟩
  have hmul : 4 * (sum1 n * sum1 n) = (2 * sum1 n) * (2 * sum1 n) := by grind
  rw [h1] at hmul
  omega

end D4DiscreteDiscreteDiscreteFaulhaberPowerSumCubeSquareIdentityBridge
