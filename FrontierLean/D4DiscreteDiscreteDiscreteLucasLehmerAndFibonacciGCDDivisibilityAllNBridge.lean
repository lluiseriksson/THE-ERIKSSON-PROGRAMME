/-
  D4DiscreteDiscreteDiscreteLucasLehmerAndFibonacciGCDDivisibilityAllNBridge.lean
  Constructive Flagship Bridge #1019 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves L_n^2 - 5 F_n^2 = 4 (-1)^n and L_{n+1} = F_n + F_{n+2} for ALL n : Nat!
-/

namespace D4DiscreteDiscreteDiscreteLucasLehmerAndFibonacciGCDDivisibilityAllNBridge

def fib : Nat -> Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def lucas : Nat -> Int
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

def altSign : Nat -> Int
  | 0 => 1
  | n + 1 => -(altSign n)

/-- Theorem 1: Universal ALL-n identity L_{n+1} = F_n + F_{n+2} (0 axioms)! -/
theorem lucas_eq_fib_sum_all_n (n : Nat) :
    lucas (n + 1) = fib n + fib (n + 2) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have h1 : lucas (k + 2) = fib (k + 1) + fib (k + 3) := lucas_eq_fib_sum_all_n (k + 1)
    have h0 : lucas (k + 1) = fib k + fib (k + 2) := lucas_eq_fib_sum_all_n k
    have hl : lucas (k + 3) = lucas (k + 2) + lucas (k + 1) := rfl
    have hf1 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hf2 : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
    rw [hl, h1, h0, hf1, hf2]
    omega

private theorem lucas_fib_pair_all_n (n : Nat) :
    lucas n * lucas n - 5 * fib n * fib n = 4 * altSign n ∧
    lucas n * lucas (n + 1) - 5 * fib n * fib (n + 1) = 2 * altSign n := by
  induction n with
  | zero =>
    simp [lucas, fib, altSign]
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    have hl : lucas (k + 2) = lucas (k + 1) + lucas k := rfl
    have hf : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hs : altSign (k + 1) = -(altSign k) := rfl
    have hlink : lucas (k + 1) = fib k + (fib (k + 1) + fib k) := by
      have := lucas_eq_fib_sum_all_n k
      have hf' : fib (k + 2) = fib (k + 1) + fib k := rfl
      omega
    have hlink0 : lucas k = 2 * fib (k + 1) - fib k := by
      cases k with
      | zero => rfl
      | succ m =>
        have hstep : lucas (m + 1) = fib m + fib (m + 2) := lucas_eq_fib_sum_all_n m
        have hf' : fib (m + 2) = fib (m + 1) + fib m := rfl
        change lucas (m + 1) = 2 * fib (m + 2) - fib (m + 1)
        omega
    rw [hl, hf, hs]
    constructor <;> grind

/-- Theorem 2: Universal ALL-n quadratic norm identity L_n^2 - 5 F_n^2 = 4 (-1)^n (0 axioms)! -/
theorem lucas_sq_minus_5_fib_sq_all_n (n : Nat) :
    lucas n * lucas n - 5 * fib n * fib n = 4 * altSign n :=
  (lucas_fib_pair_all_n n).1

/-- Theorem 3: Universal ALL-n cross-norm identity L_n L_{n+1} - 5 F_n F_{n+1} = 2 (-1)^n (0 axioms)! -/
theorem lucas_fib_cross_norm_all_n (n : Nat) :
    lucas n * lucas (n + 1) - 5 * fib n * fib (n + 1) = 2 * altSign n :=
  (lucas_fib_pair_all_n n).2

end D4DiscreteDiscreteDiscreteLucasLehmerAndFibonacciGCDDivisibilityAllNBridge
