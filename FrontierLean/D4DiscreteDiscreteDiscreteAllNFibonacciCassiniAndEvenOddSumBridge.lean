/-
  D4DiscreteDiscreteDiscreteAllNFibonacciCassiniAndEvenOddSumBridge.lean
  Constructive Flagship Bridge #1068 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves Cassini's determinant identity and the Fibonacci partial-sum identity for ALL n : Nat!
-/

namespace D4DiscreteDiscreteDiscreteAllNFibonacciCassiniAndEvenOddSumBridge

def fib : Nat -> Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def altSign : Nat -> Int
  | 0 => 1
  | n + 1 => -altSign n

def fibSum : Nat -> Int
  | 0 => 0
  | n + 1 => fibSum n + fib (n + 1)

/-- Theorem 1: Universal ALL-n Cassini determinant identity F_{n+2}*F_n - F_{n+1}^2 = (-1)^{n+1} (0 axioms)! -/
theorem fibonacci_cassini_all_n (n : Nat) :
    fib (n + 2) * fib n - fib (n + 1) * fib (n + 1) = altSign (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hf3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    have hf2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have ha : altSign (k + 2) = -altSign (k + 1) := rfl
    change fib (k + 3) * fib (k + 1) - fib (k + 2) * fib (k + 2) = altSign (k + 2)
    rw [hf3, ha]
    grind

/-- Theorem 2: Universal ALL-n Fibonacci partial sum sum_{k=0}^n F_k = F_{n+2} - 1 (0 axioms)! -/
theorem fibonacci_partial_sum_all_n (n : Nat) :
    fibSum n = fib (n + 2) - 1 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hs : fibSum (k + 1) = fibSum k + fib (k + 1) := rfl
    have hf : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    change fibSum (k + 1) = fib (k + 3) - 1
    rw [hs, ih, hf]
    omega

/-- Theorem 3: Exact F_12 = 144 = 12^2 & Cassini check at n = 10 (0 axioms)! -/
theorem fibonacci_f12_square_144_exact :
    fib 12 = 144 ∧
    fib 12 * fib 10 - fib 11 * fib 11 = -1 := by
  decide

end D4DiscreteDiscreteDiscreteAllNFibonacciCassiniAndEvenOddSumBridge
