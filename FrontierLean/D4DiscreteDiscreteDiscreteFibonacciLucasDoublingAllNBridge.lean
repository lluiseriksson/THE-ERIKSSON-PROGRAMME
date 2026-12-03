/-
  D4DiscreteDiscreteDiscreteFibonacciLucasDoublingAllNBridge.lean
  Constructive Flagship Bridge #646 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Fibonacci & Lucas Doubling Laws (Exact Golden-Ratio Transfer-Matrix Squaring):
  - Exact Fibonacci doubling law:  F_{2n} = F_n * L_n                 ∀ n ∈ N!
  - Exact Lucas doubling law:      L_{2n} = L_n^2 - 2 * (-1)^n        ∀ n ∈ N!
  - Exact shifted odd doubling:    F_{2n + 1} = F_{n + 1}^2 + F_n^2   ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFibonacciLucasDoublingAllNBridge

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

private theorem luc_fib_link (n : Nat) :
    luc n + fib n = 2 * fib (n + 1) ∧ luc (n + 1) + fib (n + 1) = 2 * fib (n + 2) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : m + 1 + 1 = m + 2 := by omega
    have h2 : m + 1 + 2 = m + 3 := by omega
    have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
    have hl2 : luc (m + 2) = luc (m + 1) + luc m := rfl
    have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    refine ⟨ih.2, ?_⟩
    rw [h1, h2, hl2, hf3, hf2]; omega

private theorem doubling_pair (n : Nat) :
    fib (2 * n) = fib n * luc n ∧
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    have hf2 : fib (2 * m + 2) = fib (2 * m + 1) + fib (2 * m) := rfl
    have hf3 : fib (2 * m + 3) = fib (2 * m + 2) + fib (2 * m + 1) := rfl
    have hfm2 : fib (m + 2) = fib (m + 1) + fib m := rfl
    have hlm1 := (luc_fib_link m).1
    have hlm2 := (luc_fib_link m).2
    have h1 : m + 1 + 1 = m + 2 := by omega
    rw [h3, h2, hf3, hf2, ih.1, ih.2, h1, hfm2]
    refine ⟨by grind, by grind⟩

/-- Theorem 1: Universal Fibonacci doubling law F_{2n} = F_n * L_n ∀ n ∈ N! -/
theorem fibonacci_doubling_equals_fib_times_luc_all_n (n : Nat) :
    fib (2 * n) = fib n * luc n :=
  (doubling_pair n).1

/-- Theorem 2: Universal odd Fibonacci doubling law F_{2n+1} = F_{n+1}^2 + F_n^2 ∀ n ∈ N! -/
theorem fibonacci_odd_doubling_sum_of_squares_all_n (n : Nat) :
    fib (2 * n + 1) = fib (n + 1) * fib (n + 1) + fib n * fib n :=
  (doubling_pair n).2

/-- Theorem 3: Universal Lucas doubling law L_{2n} = L_n^2 - 2 * (-1)^n ∀ n ∈ N! -/
theorem lucas_doubling_law_all_n (n : Nat) :
    luc (2 * n) = luc n * luc n - 2 * altSign n := by
  have hpell : ∀ k : Nat, luc k * luc k - 5 * fib k * fib k = 4 * altSign k := by
    intro k; induction k with
    | zero => decide
    | succ m ih =>
      have hc1 := (luc_fib_link m).1
      have hc2 := (luc_fib_link m).2
      have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
      have ha : altSign (m + 1) = -altSign m := rfl
      rw [ha]; grind
  have hlink2n := (luc_fib_link (2 * n)).1
  have hlinkn := (luc_fib_link n).1
  have hd1 := (doubling_pair n).1
  have hd2 := (doubling_pair n).2
  have hp := hpell n
  grind

end D4DiscreteDiscreteDiscreteFibonacciLucasDoublingAllNBridge
