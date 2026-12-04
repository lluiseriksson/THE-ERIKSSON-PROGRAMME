/-
  D4DiscreteDiscreteDiscreteLucasFibonacciCompanionIdentitiesAllNBridge.lean
  Constructive Flagship Bridge #725 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Lucas-Fibonacci Algebraic Number-Field Q(√5) Companion Identities:
  - Lucas sequence L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n
  - Universal companion identity: L_{n+1} = F_n + F_{n+2} and 5 * F_{n+1} = L_n + L_{n+2}  ∀ n ∈ N!
  - Universal Pell-norm identity: L_n^2 - 5 * F_n^2 = 4 * (-1)^n  ∀ n ∈ N!
  - Universal cross-product identity: L_n * F_{n+1} - F_n * L_{n+1} = 2 * (-1)^n  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteLucasFibonacciCompanionIdentitiesAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def lucas : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal companion relations L_{n+1} = F_n + F_{n+2} and 5 F_{n+1} = L_n + L_{n+2} ∀ n ∈ N! -/
theorem lucas_fibonacci_companion_linear_all_n (n : Nat) :
    (lucas (n + 1) = fib n + fib (n + 2) ∧ lucas (n + 2) = fib (n + 1) + fib (n + 3)) ∧
    (5 * fib (n + 1) = lucas n + lucas (n + 2) ∧ 5 * fib (n + 2) = lucas (n + 1) + lucas (n + 3)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hf : fib (m + 4) = fib (m + 3) + fib (m + 2) := rfl
    have hl : lucas (m + 4) = lucas (m + 3) + lucas (m + 2) := rfl
    have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hl3 : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := rfl
    have h4 : m + 1 + 3 = m + 4 := by omega
    have h3 : m + 1 + 2 = m + 3 := by omega
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h4, h3, h2, hf, hl]
    grind

/-- Theorem 2: UNIVERSAL Q(√5) NORM IDENTITY L_n^2 - 5 * F_n^2 = 4 * (-1)^n ∀ n ∈ N! -/
theorem lucas_fibonacci_norm_identity_all_n (n : Nat) :
    lucas n * lucas n - 5 * fib n * fib n = 4 * altSign n ∧
    lucas (n + 1) * lucas (n + 1) - 5 * fib (n + 1) * fib (n + 1) = 4 * altSign (n + 1) ∧
    lucas n * lucas (n + 1) - 5 * fib n * fib (n + 1) = 2 * altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hf : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hl : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
    have hs1 : altSign (m + 1) = -altSign m := rfl
    have hs2 : altSign (m + 2) = -altSign (m + 1) := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hf, hl, hs2, hs1]
    rw [hs1] at ih
    grind

/-- Theorem 3: Universal Casoratian cross-identity L_n F_{n+1} - F_n L_{n+1} = 2 * (-1)^n ∀ n ∈ N! -/
theorem lucas_fibonacci_casoratian_all_n (n : Nat) :
    lucas n * fib (n + 1) - fib n * lucas (n + 1) = 2 * altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hf : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hl : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
    have hs : altSign (m + 1) = -altSign m := rfl
    have h2 : m + 1 + 1 = m + 2 := by omega
    rw [h2, hf, hl, hs]; grind

end D4DiscreteDiscreteDiscreteLucasFibonacciCompanionIdentitiesAllNBridge
