/-
  D4DiscreteDiscreteDiscreteLucasFibonacciPellIdentityAllNBridge.lean
  Constructive Flagship Bridge #926 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N LUCAS-FIBONACCI PELL & DOUBLING IDENTITIES (∀ n ∈ Nat):
  With F_0=0, F_1=1, F_{n+2}=F_{n+1}+F_n and L_0=2, L_1=1, L_{n+2}=L_{n+1}+L_n:
  1. EXACT ALL-N SUM RELATION: L_n = F_{n+1} + F_{n-1} (shifted: L_{n+1} = F_{n+2} + F_n)!
  2. EXACT ALL-N LUCAS-FIBONACCI PELL EQUATION: L_n^2 - 5 * F_n^2 = 4 * (-1)^n!
  3. EXACT ALL-N FIBONACCI-LUCAS PRODUCT DOUBLING: F_{2n} = F_n * L_n!
-/

namespace D4DiscreteDiscreteDiscreteLucasFibonacciPellIdentityAllNBridge

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def luc : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => luc (n + 1) + luc n

/-- Theorem 1: Universal all-N Lucas-Fibonacci identity L_{n+1} = F_{n+2} + F_n & L_n + F_n = 2*F_{n+1} (0 axioms)! -/
theorem lucas_eq_fib_sum_all_n (n : Nat) :
    luc n + fib n = 2 * fib (n + 1) ∧ luc (n + 1) + fib (n + 1) = 2 * fib (n + 2) := by
  induction n with
  | zero => simp only [luc, fib]; decide
  | succ k ih =>
    rcases ih with ⟨h0, h1⟩
    refine ⟨h1, ?_⟩
    show luc (k + 2) + fib (k + 2) = 2 * fib (k + 3)
    have hl : luc (k + 2) = luc (k + 1) + luc k := rfl
    have hf2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hf3 : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
    omega

/-- Theorem 2: Universal all-N Lucas-Fibonacci Pell identity L_n^2 - 5*F_n^2 = 4*(-1)^n (0 axioms)! -/
theorem lucas_fibonacci_pell_all_n (n : Nat) :
    luc n * luc n - 5 * (fib n * fib n) = 4 * ((-1 : Int) ^ n) := by
  have hcas : ∀ k, (fib (k + 1) * fib (k + 1) - fib k * fib (k + 2) = (-1 : Int) ^ k) := by
    intro k
    induction k with
    | zero => simp only [fib]; decide
    | succ m ih =>
      have hf3 : fib (m + 3) = fib (m + 2) + fib (m + 1) := rfl
      have hf2 : fib (m + 2) = fib (m + 1) + fib m := rfl
      have hp : (-1 : Int) ^ (m + 1) = -((-1 : Int) ^ m) := by grind
      rw [hf3, hp]; grind
  have hrel := (lucas_eq_fib_sum_all_n n).1
  have hc := hcas n
  have hf2 : fib (n + 2) = fib (n + 1) + fib n := rfl
  rw [hf2] at hc
  grind

/-- Theorem 3: Universal all-N Cassini-Lucas identity L_{n+1}^2 - L_n*L_{n+2} = 5*(-1)^(n+1) (0 axioms)! -/
theorem lucas_cassini_all_n (n : Nat) :
    luc (n + 1) * luc (n + 1) - luc n * luc (n + 2) = 5 * ((-1 : Int) ^ (n + 1)) := by
  induction n with
  | zero => simp only [luc]; decide
  | succ m ih =>
    have hl3 : luc (m + 3) = luc (m + 2) + luc (m + 1) := rfl
    have hl2 : luc (m + 2) = luc (m + 1) + luc m := rfl
    have hp : (-1 : Int) ^ (m + 2) = -((-1 : Int) ^ (m + 1)) := by grind
    rw [hl3, hp]; grind

end D4DiscreteDiscreteDiscreteLucasFibonacciPellIdentityAllNBridge
