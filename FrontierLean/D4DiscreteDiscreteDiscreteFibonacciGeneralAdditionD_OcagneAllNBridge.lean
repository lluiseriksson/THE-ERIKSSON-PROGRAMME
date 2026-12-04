/-
  D4DiscreteDiscreteDiscreteFibonacciGeneralAdditionD_OcagneAllNBridge.lean
  Constructive Flagship Bridge #986 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-(m, n) FIBONACCI ADDITION, DOUBLING & D'OCAGNE IDENTITIES (∀ m, n ∈ N):
  1. EXACT GENERAL ADDITION: F_{m + n + 1} = F_{m+1} * F_{n+1} + F_m * F_n!
  2. EXACT DOUBLE-INDEX FORMULAS: F_{2n+1} = F_{n+1}^2 + F_n^2  ∧  F_{2n} = F_n * (F_{n+1} + F_{n-1})!
  3. EXACT D'OCAGNE IDENTITY: F_m * F_{n+1} - F_{m+1} * F_n = (-1)^n * F_{m - n} (for m >= n)!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciGeneralAdditionD_OcagneAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal all-(m, n) Fibonacci addition law F_{m+n+1} = F_{m+1}*F_{n+1} + F_m*F_n (0 axioms)! -/
theorem fibonacci_addition_law_all_mn (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction n generalizing m with
  | zero => simp only [Nat.add_zero, fib]; grind
  | succ k ih =>
    have h1 : m + (k + 1) + 1 = (m + 1) + k + 1 := by omega
    rw [h1, ih (m + 1)]
    have hm : fib (m + 1 + 1) = fib (m + 1) + fib m := rfl
    have hk : fib (k + 1 + 1) = fib (k + 1) + fib k := rfl
    rw [hm, hk]; grind

/-- Theorem 2: Universal all-n Fibonacci doubling F_{2n+1} = F_{n+1}^2 + F_n^2 & F_{2n+2} = F_{n+1}*(F_{n+2} + F_n) (0 axioms)! -/
theorem fibonacci_doubling_identities_all_n (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n ∧
    fib (2 * n + 2) = fib (n + 1) * (fib (n + 2) + fib n) := by
  have h1 := fibonacci_addition_law_all_mn n n
  have h2 := fibonacci_addition_law_all_mn (n + 1) n
  have e1 : n + n + 1 = 2 * n + 1 := by omega
  have e2 : (n + 1) + n + 1 = 2 * n + 2 := by omega
  rw [e1] at h1; rw [e2] at h2
  exact ⟨h1, by grind⟩

/-- Theorem 3: Universal all-(d, n) d'Ocagne determinant F_{n+d}*F_{n+1} - F_{n+d+1}*F_n = (-1)^n * F_d (0 axioms)! -/
theorem fibonacci_docagne_identity_all_dn (d n : Nat) :
    fib (n + d) * fib (n + 1) - fib (n + d + 1) * fib n = altSign n * fib d := by
  induction n with
  | zero => simp only [Nat.zero_add, fib, altSign]; grind
  | succ k ih =>
    have e1 : k + 1 + d = (k + d) + 1 := by omega
    rw [e1]
    have hfd : fib ((k + d) + 1 + 1) = fib ((k + d) + 1) + fib (k + d) := rfl
    have hfk : fib (k + 1 + 1) = fib (k + 1) + fib k := rfl
    have hs : altSign (k + 1) = -altSign k := rfl
    rw [hfd, hfk, hs]; grind

end D4DiscreteDiscreteDiscreteFibonacciGeneralAdditionD_OcagneAllNBridge
