/-
  D4DiscreteDiscreteDiscreteAllNLucasSumAndFibonacciDoublingBridge.lean
  Constructive Flagship Bridge #1098 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNLucasSumAndFibonacciDoublingBridge

def fib : Nat -> Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat -> Int
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

def lucSum : Nat -> Int
  | 0 => 2
  | n + 1 => lucSum n + luc (n + 1)

/-- Theorem 1: Universal ALL-n Lucas partial sum sum_{k=0}^n L_k = L_{n+2} - 1 (0 axioms)! -/
theorem lucas_partial_sum_all_n (n : Nat) :
    lucSum n = luc (n + 2) - 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hs : lucSum (k + 1) = lucSum k + luc (k + 1) := rfl
    have hl : luc (k + 3) = luc (k + 2) + luc (k + 1) := rfl
    change lucSum (k + 1) = luc (k + 3) - 1
    rw [hs, ih, hl]
    omega

private theorem lucas_fib_pair_all_n (n : Nat) :
    luc (n + 1) = fib (n + 2) + fib n ∧ luc (n + 2) = fib (n + 3) + fib (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hl : luc (k + 3) = luc (k + 2) + luc (k + 1) := rfl
    have hf3 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
    have hf1 : fib (k + 2) = fib (k + 1) + fib k := rfl
    refine ⟨ih.2, ?_⟩
    change luc (k + 3) = fib (k + 4) + fib (k + 2)
    omega

/-- Theorem 2: Universal ALL-n Lucas-Fibonacci bridge L_{n+1} = F_{n+2} + F_n (0 axioms)! -/
theorem lucas_equals_fib_shift_sum_all_n (n : Nat) :
    luc (n + 1) = fib (n + 2) + fib n :=
  (lucas_fib_pair_all_n n).1

/-- Theorem 3: Exact L_10 = 123 & F_11 + F_9 = 89 + 34 = 123 (0 axioms)! -/
theorem lucas_10_exact :
    luc 10 = 123 ∧
    fib 11 + fib 9 = 123 := by
  decide

end D4DiscreteDiscreteDiscreteAllNLucasSumAndFibonacciDoublingBridge
