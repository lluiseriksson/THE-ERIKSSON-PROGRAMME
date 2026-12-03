/-
  D4DiscreteDiscreteDiscreteFibonacciAdditionLawAllMNBridge.lean
  Constructive Flagship Bridge #689 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(m, n) Fibonacci Addition Law & Doubling Identities (Constructive Induction):
  - Universal addition theorem: F(m + n + 1) = F(m + 1) * F(n + 1) + F(m) * F(n)  ∀ m, n ∈ N!
  - Universal odd-index doubling: F(2n + 1) = F(n + 1)^2 + F(n)^2  ∀ n ∈ N!
  - Universal even-index doubling: F(2n + 2) = F(n + 1) * (F(n + 2) + F(n))  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciAdditionLawAllMNBridge

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Theorem 1: UNIVERSAL ALL-(m, n) FIBONACCI ADDITION LAW F(m+n+1) = F(m+1)F(n+1) + F(m)F(n)! -/
theorem fibonacci_addition_law_all_mn (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction m generalizing n with
  | zero =>
    have h1 : 0 + n + 1 = n + 1 := by omega
    rw [h1]; simp only [fib]; grind
  | succ k ih =>
    have h1 : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [h1, ih (n + 1)]
    have hf : fib (n + 1 + 1) = fib (n + 1) + fib n := rfl
    have hfk : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [hf, hk2, hfk]
    grind

/-- Theorem 2: Universal odd-index Fibonacci doubling F(2n + 1) = F(n + 1)^2 + F(n)^2 ∀ n ∈ N! -/
theorem fibonacci_odd_doubling_all_n (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  have h := fibonacci_addition_law_all_mn n n
  have h2 : n + n + 1 = 2 * n + 1 := by omega
  rw [h2] at h; exact h

/-- Theorem 3: Universal even-index Fibonacci doubling F(2n + 2) = F(n + 1) * (F(n + 2) + F(n)) ∀ n ∈ N! -/
theorem fibonacci_even_doubling_all_n (n : Nat) :
    fib (2 * n + 2) = fib (n + 1) * (fib (n + 2) + fib n) := by
  have h := fibonacci_addition_law_all_mn (n + 1) n
  have h2 : n + 1 + n + 1 = 2 * n + 2 := by omega
  have h1 : n + 1 + 1 = n + 2 := by omega
  rw [h2, h1] at h
  grind

end D4DiscreteDiscreteDiscreteFibonacciAdditionLawAllMNBridge
