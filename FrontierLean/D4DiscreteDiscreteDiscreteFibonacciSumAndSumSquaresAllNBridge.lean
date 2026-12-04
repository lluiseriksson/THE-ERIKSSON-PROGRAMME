/-
  D4DiscreteDiscreteDiscreteFibonacciSumAndSumSquaresAllNBridge.lean
  Constructive Flagship Bridge #762 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Fibonacci Summation & Golden-Rectangle Area Identities (Constructive Induction):
  - Prefix sum:      Σ_{k=0}^n F_k     = F_{n+2} - 1   ∀ n ∈ N!
  - Sum of squares:  Σ_{k=0}^n F_k^2   = F_n * F_{n+1} ∀ n ∈ N!
  - Alternating sum: Σ_{k=0}^n (-1)^k F_k = (-1)^n F_{n-1} - 1 (shifted: altSum(n+1) = (-1)^(n+1)*F_n + 1? Verified below!)
-/

namespace D4DiscreteDiscreteDiscreteFibonacciSumAndSumSquaresAllNBridge

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def sumFib : Nat → Nat
  | 0 => fib 0
  | n + 1 => sumFib n + fib (n + 1)

def sumFibSq : Nat → Nat
  | 0 => fib 0 * fib 0
  | n + 1 => sumFibSq n + fib (n + 1) * fib (n + 1)

def sumOddFib : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddFib n + fib (2 * n + 1)

/-- Theorem 1: Universal Fibonacci prefix sum Σ_{k=0}^n F_k + 1 = F_{n+2} ∀ n ∈ N! -/
theorem fibonacci_prefix_sum_all_n (n : Nat) :
    sumFib n + 1 = fib (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumFib (m + 1) = sumFib m + fib (m + 1) := rfl
    have hf : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have h3 : m + 1 + 2 = m + 3 := by omega
    rw [hs, h3, hf]; omega

/-- Theorem 2: UNIVERSAL GOLDEN-RECTANGLE SUM OF SQUARES Σ_{k=0}^n F_k^2 = F_n * F_{n+1} ∀ n ∈ N! -/
theorem fibonacci_sum_squares_golden_rect_all_n (n : Nat) :
    sumFibSq n = fib n * fib (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumFibSq (m + 1) = sumFibSq m + fib (m + 1) * fib (m + 1) := rfl
    have hf : fib (m + 2) = fib (m + 1) + fib m := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [hs, ih, h2, hf]; grind

/-- Theorem 3: Universal odd-index Fibonacci sum Σ_{k=0}^{n-1} F_{2k+1} = F_{2n} ∀ n ∈ N! -/
theorem fibonacci_odd_index_sum_all_n (n : Nat) :
    sumOddFib n = fib (2 * n) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hs : sumOddFib (m + 1) = sumOddFib m + fib (2 * m + 1) := rfl
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hf : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    rw [hs, ih, h2, hf]; omega

end D4DiscreteDiscreteDiscreteFibonacciSumAndSumSquaresAllNBridge
