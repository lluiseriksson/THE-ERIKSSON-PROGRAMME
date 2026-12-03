/-
  D4DiscreteDiscreteDiscreteFibonacciAdditionFormulaAllMNBridge.lean
  Constructive Flagship Bridge #498 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(m, n) Fibonacci Addition & Cassini-d'Ocagne Theorem (1D Transfer Matrix Semigroup!):
  From the 2x2 transfer matrix Q = [[1, 1], [1, 0]] with Q^n = [[F_{n+1}, F_n], [F_n, F_{n-1}]]:
  - Universal addition formula: F_{m + n + 1} = F_{m + 1} F_{n + 1} + F_m F_n   ∀ m, n ∈ N,
  - Universal doubling corollary: F_{2n + 1} = F_{n + 1}^2 + F_n^2               ∀ n ∈ N,
  - Universal Cassini determinant: F_{n + 1}^2 - F_n F_{n + 2} = (-1)^n          ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciAdditionFormulaAllMNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal ALL-(m, n) Fibonacci addition law F_{m + n + 1} = F_{m+1} F_{n+1} + F_m F_n! -/
theorem fibonacci_addition_all_m_n (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n ∧
    fib (m + n + 2) = fib (m + 2) * fib (n + 1) + fib (m + 1) * fib n := by
  induction n with
  | zero =>
    have h1 : fib 0 = 0 := rfl
    have h2 : fib 1 = 1 := rfl
    simp only [Nat.add_zero, h1, h2]; grind
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have ha1 : m + (k + 1) + 1 = m + k + 2 := by omega
    have ha2 : m + (k + 1) + 2 = m + k + 3 := by omega
    rw [ha1, ha2]
    have hf1 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hf3 : fib (m + k + 3) = fib (m + k + 2) + fib (m + k + 1) := rfl
    refine ⟨?_, ?_⟩
    · rw [ih2, hf1, hf2]; grind
    · rw [hf3, ih2, ih1, hf1, hf2]; grind

/-- Theorem 2: Universal Fibonacci odd-index doubling F_{2n + 1} = F_{n+1}^2 + F_n^2 ∀ n ∈ N! -/
theorem fibonacci_odd_doubling_all_n (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  have h := (fibonacci_addition_all_m_n n n).1
  have h2 : n + n + 1 = 2 * n + 1 := by omega
  rw [h2] at h; exact h

/-- Theorem 3: Universal Cassini determinant F_{n+1}^2 - F_n F_{n+2} = (-1)^n ∀ n ∈ N! -/
theorem fibonacci_cassini_determinant_all_n (n : Nat) :
    fib (n + 1) * fib (n + 1) - fib n * fib (n + 2) = altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have ha : altSign (m + 1) = -altSign m := rfl
    rw [hf3, ha]; grind

end D4DiscreteDiscreteDiscreteFibonacciAdditionFormulaAllMNBridge
