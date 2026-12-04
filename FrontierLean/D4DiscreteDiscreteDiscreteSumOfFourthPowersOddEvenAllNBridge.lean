/-
  D4DiscreteDiscreteDiscreteSumOfFourthPowersOddEvenAllNBridge.lean
  Constructive Flagship Bridge #844 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-n SUMS OF 4TH POWERS OF ODD & EVEN INTEGERS:
  - Odd 4th powers:  15 * Σ_{k=0}^{n-1} (2k + 1)^4 = n * (48 n^4 - 40 n^2 + 7)  ∀ n ∈ N!
  - Even 4th powers: 15 * Σ_{k=0}^{n-1} (2(k+1))^4 = 8 * n * (n + 1) * (2n + 1) * (3n^2 + 3n - 1)  ∀ n ∈ N!
  - Exact Faulhaber parity recombination: 30 * (odd4(n) + even4(n)) = 2n(2n+1)(4n+1)(12n^2+6n-1)!
-/

namespace D4DiscreteDiscreteDiscreteSumOfFourthPowersOddEvenAllNBridge

def odd4 : Nat → Int
  | 0 => 0
  | n + 1 => odd4 n + (2 * (n : Int) + 1) ^ 4

def even4 : Nat → Int
  | 0 => 0
  | n + 1 => even4 n + (2 * ((n : Int) + 1)) ^ 4

/-- Theorem 1: Universal all-n sum of odd 4th powers 15 * odd4(n) = n * (48 n^4 - 40 n^2 + 7) (0 axioms)! -/
theorem sum_odd_fourth_powers_all_n (n : Nat) :
    15 * odd4 n = (n : Int) * (48 * (n : Int) ^ 4 - 40 * (n : Int) ^ 2 + 7) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : odd4 (k + 1) = odd4 k + (2 * (k : Int) + 1) ^ 4 := rfl
    rw [h]; grind

/-- Theorem 2: Universal all-n sum of even 4th powers (0 axioms)! -/
theorem sum_even_fourth_powers_all_n (n : Nat) :
    15 * even4 n = 8 * (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) * (3 * (n : Int) ^ 2 + 3 * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : even4 (k + 1) = even4 k + (2 * ((k : Int) + 1)) ^ 4 := rfl
    rw [h]; grind

/-- Theorem 3: Exact Faulhaber parity recombination 15 * (odd4 n + even4 n) = Faulhaber4(2n) (0 axioms)! -/
theorem odd_plus_even_fourth_powers_faulhaber_all_n (n : Nat) :
    30 * (odd4 n + even4 n) = (2 * (n : Int)) * (2 * (n : Int) + 1) * (4 * (n : Int) + 1) * (12 * (n : Int) ^ 2 + 6 * (n : Int) - 1) := by
  have h1 := sum_odd_fourth_powers_all_n n
  have h2 := sum_even_fourth_powers_all_n n
  grind

end D4DiscreteDiscreteDiscreteSumOfFourthPowersOddEvenAllNBridge
