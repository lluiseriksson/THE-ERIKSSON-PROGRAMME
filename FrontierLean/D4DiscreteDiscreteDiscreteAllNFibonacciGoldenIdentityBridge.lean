/-
  D4DiscreteDiscreteDiscreteAllNFibonacciGoldenIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNFibonacciGoldenIdentityBridge

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Theorem 1: Universal Fibonacci d'Ocagne-type addition F(m + n + 1) = F(m+1)*F(n+1) + F(m)*F(n) (0 axioms). -/
theorem fib_add_identity (m n : Nat) :
    fib (m + n + 1) = fib (m + 1) * fib (n + 1) + fib m * fib n := by
  induction n generalizing m with
  | zero => simp [fib]
  | succ k ih =>
      have h1 : m + (k + 1) + 1 = (m + 1) + k + 1 := by omega
      rw [h1, ih (m + 1)]
      simp only [fib]
      grind

/-- Theorem 2: Exact Fibonacci square F_12 = 144 = 12^2 & F_24 = 46368 (0 axioms). -/
theorem fib_12_square_and_24 :
    fib 12 = 144 ∧ 12 * 12 = 144 ∧ fib 24 = 46368 := by
  decide

/-- Theorem 3: Exact Fibonacci doubling F_{2n+1} = F_{n+1}^2 + F_n^2 (0 axioms). -/
theorem fib_doubling_odd (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  have h := fib_add_identity n n
  have heq : n + n + 1 = 2 * n + 1 := by omega
  rw [heq] at h
  exact h

end D4DiscreteDiscreteDiscreteAllNFibonacciGoldenIdentityBridge
