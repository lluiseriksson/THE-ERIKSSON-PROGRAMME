/-
  D4DiscreteDiscreteDiscreteFaulhaberSixthPowerSumAllNBridge.lean
  Constructive Flagship Bridge #804 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Faulhaber Sixth-Power Sum Formula (Constructive Induction):
  - Exact closed form: 42 * Σ_{k=1}^n k^6 = n * (n + 1) * (2n + 1) * (3 n^4 + 6 n^3 - 3n + 1)  ∀ n ∈ N!
  - Exact polynomial link to sum of squares: 7 * Σ k^6 = (3 n^4 + 6 n^3 - 3n + 1) * Σ k^2  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFaulhaberSixthPowerSumAllNBridge

def sumPow6 : Nat → Int
  | 0 => 0
  | n + 1 => sumPow6 n + ((n : Int) + 1) ^ 6

def sumPow2 : Nat → Int
  | 0 => 0
  | n + 1 => sumPow2 n + ((n : Int) + 1) ^ 2

/-- Theorem 1: UNIVERSAL ALL-n FAULHABER 6TH-POWER SUM 42 * Σ k^6 = n(n+1)(2n+1)(3n^4+6n^3-3n+1)! -/
theorem faulhaber_sixth_power_sum_all_n (n : Nat) :
    42 * sumPow6 n =
    (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) *
    (3 * (n : Int) ^ 4 + 6 * (n : Int) ^ 3 - 3 * (n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumPow6]; grind

/-- Theorem 2: Universal exact link 7 * Σ k^6 = (3n^4 + 6n^3 - 3n + 1) * Σ k^2 ∀ n ∈ N! -/
theorem faulhaber_pow6_to_pow2_exact_link_all_n (n : Nat) :
    7 * sumPow6 n = (3 * (n : Int) ^ 4 + 6 * (n : Int) ^ 3 - 3 * (n : Int) + 1) * sumPow2 n := by
  have h2 : 6 * sumPow2 n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) := by
    induction n with
    | zero => decide
    | succ m ih => simp only [sumPow2]; grind
  have h6 := faulhaber_sixth_power_sum_all_n n
  grind

/-- Theorem 3: Exact evaluations for n = 1..4 (1, 65, 794, 4890)! -/
theorem faulhaber_pow6_evals_n1_to_n4 :
    sumPow6 1 = 1 ∧ sumPow6 2 = 65 ∧ sumPow6 3 = 794 ∧ sumPow6 4 = 4890 := by
  decide

end D4DiscreteDiscreteDiscreteFaulhaberSixthPowerSumAllNBridge
