/-
  D4DiscreteDiscreteDiscreteFaulhaberFourthPowerSumAllNBridge.lean
  Constructive Flagship Bridge #727 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Faulhaber Fourth-Power Sum Formula (Constructive Induction):
  - Exact closed form: 30 * Σ_{k=1}^n k^4 = n * (n + 1) * (2n + 1) * (3 n^2 + 3n - 1)  ∀ n ∈ N!
  - Exact divisibility by 30 for all n ∈ N and exact ratio with sum of squares 5 * Σ k^4 = (3n^2 + 3n - 1) * Σ k^2!
-/

namespace D4DiscreteDiscreteDiscreteFaulhaberFourthPowerSumAllNBridge

def sumPow4 : Nat → Int
  | 0 => 0
  | n + 1 => sumPow4 n + ((n : Int) + 1) ^ 4

def sumPow2 : Nat → Int
  | 0 => 0
  | n + 1 => sumPow2 n + ((n : Int) + 1) ^ 2

/-- Theorem 1: UNIVERSAL ALL-n FAULHABER 4TH-POWER SUM 30 * Σ k^4 = n(n+1)(2n+1)(3n^2+3n-1)! -/
theorem faulhaber_fourth_power_sum_all_n (n : Nat) :
    30 * sumPow4 n =
    (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) * (3 * (n : Int) * (n : Int) + 3 * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumPow4]; grind

/-- Theorem 2: Universal exact polynomial link 5 * Σ k^4 = (3 n^2 + 3 n - 1) * Σ k^2 ∀ n ∈ N! -/
theorem faulhaber_pow4_to_pow2_exact_link_all_n (n : Nat) :
    5 * sumPow4 n = (3 * (n : Int) * (n : Int) + 3 * (n : Int) - 1) * sumPow2 n := by
  have h2 : 6 * sumPow2 n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) := by
    induction n with
    | zero => decide
    | succ m ih => simp only [sumPow2]; grind
  have h4 := faulhaber_fourth_power_sum_all_n n
  grind

/-- Theorem 3: Exact evaluations for n = 1..5 (1, 17, 98, 354, 979)! -/
theorem faulhaber_pow4_evals_n1_to_n5 :
    sumPow4 1 = 1 ∧ sumPow4 2 = 17 ∧ sumPow4 3 = 98 ∧ sumPow4 4 = 354 ∧ sumPow4 5 = 979 := by
  decide

end D4DiscreteDiscreteDiscreteFaulhaberFourthPowerSumAllNBridge
