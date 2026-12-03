/-
  D4DiscreteDiscreteDiscreteLucasFibonacciCassiniAllNBridge.lean
  Constructive Flagship Bridge #534 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Lucas & Fibonacci Algebraic Number-Field Q(√5) Norm Identities:
  - L_0 = 2, L_1 = 1, L_{n+2} = L_{n+1} + L_n;  F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n!
  - Exact coupling law: L_n + F_n = 2 F_{n+1} ∀ n ∈ N!
  - Exact shift law:    L_{n+1} = F_{n+2} + F_n ∀ n ∈ N!
  - Exact norm / Pell-Cassini-Lucas invariant: L_n^2 - 5 F_n^2 = 4 * (-1)^n ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteLucasFibonacciCassiniAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

/-- Theorem 1: Universal Lucas-Fibonacci coupling L_n + F_n = 2 F_{n+1} & L_{n+1} = F_{n+2} + F_n! -/
theorem lucas_fibonacci_linear_coupling_all_n (n : Nat) :
    (luc n + fib n = 2 * fib (n + 1) ∧ luc (n + 1) + fib (n + 1) = 2 * fib (n + 2)) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : m + 1 + 1 = m + 2 := by omega
    have h2 : m + 1 + 2 = m + 3 := by omega
    have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hl2 : luc (m + 2) = luc (m + 1) + luc m := rfl
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    refine ⟨ih.2, ?_⟩
    rw [h1, h2, hl2, hf3, hf2]
    omega

/-- Theorem 2: Exact shifted representation L_{n+1} = F_{n+2} + F_n ∀ n ∈ N! -/
theorem lucas_equals_shifted_fibonacci_sum_all_n (n : Nat) :
    luc (n + 1) = fib (n + 2) + fib n := by
  have h := (lucas_fibonacci_linear_coupling_all_n n).2
  have hf : fib (n + 2) = fib (n + 1) + fib n := rfl
  omega

/-- Theorem 3: Universal Q(√5) norm law L_n^2 - 5 F_n^2 = 4 * (-1)^n ∀ n ∈ N! -/
theorem lucas_fibonacci_pell_norm_all_n (n : Nat) :
    luc n * luc n - 5 * fib n * fib n = 4 * altSign n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hc := (lucas_fibonacci_linear_coupling_all_n m).1
    have hs : luc (m + 1) = fib (m + 2) + fib m := lucas_equals_shifted_fibonacci_sum_all_n m
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have ha : altSign (m + 1) = -altSign m := rfl
    rw [ha]
    grind

end D4DiscreteDiscreteDiscreteLucasFibonacciCassiniAllNBridge
