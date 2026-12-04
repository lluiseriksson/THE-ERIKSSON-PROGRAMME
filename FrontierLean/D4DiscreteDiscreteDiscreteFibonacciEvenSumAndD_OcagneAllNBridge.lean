/-
  D4DiscreteDiscreteDiscreteFibonacciEvenSumAndD_OcagneAllNBridge.lean
  Constructive Flagship Bridge #764 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Even-Index Fibonacci Sum & Exact d'Ocagne / Cassini Recurrences (Constructive Induction):
  - Even-index sum: Σ_{k=0}^n F_{2k} + 1 = F_{2n+1}   ∀ n ∈ N!
  - Cassini identity: F_{n+1}^2 - F_n * F_{n+2} = (-1)^n  ∀ n ∈ N!
  - Catalan-Fibonacci generalization (k=2): F_{n+2}^2 - F_n * F_{n+4} = -(-1)^n  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciEvenSumAndD_OcagneAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

def sumEvenFib : Nat → Int
  | 0 => fib 0
  | n + 1 => sumEvenFib n + fib (2 * (n + 1))

/-- Theorem 1: Universal even-index Fibonacci sum Σ_{k=0}^n F_{2k} + 1 = F_{2n+1} ∀ n ∈ N! -/
theorem fibonacci_even_index_sum_all_n (n : Nat) :
    sumEvenFib n + 1 = fib (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumEvenFib (m + 1) = sumEvenFib m + fib (2 * (m + 1)) := rfl
    have h1 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have hf : fib ((2 * m + 1) + 2) = fib ((2 * m + 1) + 1) + fib (2 * m + 1) := rfl
    rw [hs, h1, h2, hf]; omega

/-- Theorem 2: UNIVERSAL CASSINI IDENTITY F_{n+1}^2 - F_n * F_{n+2} = (-1)^n ∀ n ∈ N! -/
theorem fibonacci_cassini_identity_all_n (n : Nat) :
    fib (n + 1) * fib (n + 1) - fib n * fib (n + 2) = altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : m + 1 + 1 = m + 2 := by omega
    have h3 : m + 1 + 2 = m + 3 := by omega
    have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    rw [h3, h2, hf3, hs]; grind

/-- Theorem 3: Universal Catalan-Fibonacci step-2 identity F_{n+2}^2 - F_n * F_{n+4} = (-1)^n ∀ n ∈ N! -/
theorem fibonacci_catalan_step2_all_n (n : Nat) :
    fib (n + 2) * fib (n + 2) - fib n * fib (n + 4) = altSign n := by
  have hc := fibonacci_cassini_identity_all_n n
  have hf4 : fib (n + 4) = fib (n + 3) + fib (n + 2) := rfl
  have hf3 : fib (n + 3) = fib (n + 2) + fib (n + 1) := rfl
  have hf2 : fib (n + 2) = fib (n + 1) + fib n := rfl
  rw [hf4, hf3, hf2]
  rw [hf2] at hc
  grind

end D4DiscreteDiscreteDiscreteFibonacciEvenSumAndD_OcagneAllNBridge
