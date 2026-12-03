/-
  D4DiscreteDiscreteDiscreteFibonacciEvenOddPartialSumsAllNBridge.lean
  Constructive Flagship Bridge #514 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Fibonacci Cumulative & Parity-Split Sum Laws:
  - Total sum: Σ_{k=0}^n F_k + 1 = F_{n + 2}          ∀ n ∈ N,
  - Odd-index sum: Σ_{k=0}^n F_{2k + 1} = F_{2n + 2}  ∀ n ∈ N,
  - Even-index sum: Σ_{k=0}^n F_{2k} + 1 = F_{2n + 1} ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciEvenOddPartialSumsAllNBridge

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def fibSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibSum n + fib (n + 1)

def fibOddSum : Nat → Nat
  | 0 => fib 1
  | n + 1 => fibOddSum n + fib (2 * (n + 1) + 1)

def fibEvenSum : Nat → Nat
  | 0 => fib 0
  | n + 1 => fibEvenSum n + fib (2 * (n + 1))

/-- Theorem 1: Universal Fibonacci total sum Σ_{k=0}^n F_k + 1 = F_{n + 2} ∀ n ∈ N! -/
theorem fibonacci_total_sum_all_n (n : Nat) :
    fibSum n + 1 = fib (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h3 : m + 1 + 2 = m + 3 := by omega
    have hf : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    simp only [fibSum]; rw [h3]; omega

/-- Theorem 2: Universal Fibonacci odd-index sum Σ_{k=0}^n F_{2k + 1} = F_{2n + 2} ∀ n ∈ N! -/
theorem fibonacci_odd_index_sum_all_n (n : Nat) :
    fibOddSum n = fib (2 * n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
    have h2 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    simp only [fibOddSum, h1, h2]
    have hf : fib (2 * m + 4) = fib (2 * m + 3) + fib (2 * m + 2) := rfl
    omega

/-- Theorem 3: Universal Fibonacci even-index sum Σ_{k=0}^n F_{2k} + 1 = F_{2n + 1} ∀ n ∈ N! -/
theorem fibonacci_even_index_sum_all_n (n : Nat) :
    fibEvenSum n + 1 = fib (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h3 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
    simp only [fibEvenSum, h2]
    rw [h3]
    have hf : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    omega

end D4DiscreteDiscreteDiscreteFibonacciEvenOddPartialSumsAllNBridge
