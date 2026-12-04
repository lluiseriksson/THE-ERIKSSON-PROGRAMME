/-
  D4DiscreteDiscreteDiscreteOddSumSquareAndCenteredHexCubeAllNBridge.lean
  Constructive Flagship Bridge #752 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Figurate Power Identities (Constructive Induction):
  - Galileo odd-number law:    Σ_{k=0}^{n-1} (2k + 1) = n^2  ∀ n ∈ N!
  - Centered-hexagonal cube:   Σ_{k=0}^{n-1} (3k^2 + 3k + 1) = n^3  ∀ n ∈ N!
  - Quartic layer sum:         Σ_{k=0}^{n-1} (4k^3 + 6k^2 + 4k + 1) = n^4  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteOddSumSquareAndCenteredHexCubeAllNBridge

def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

def sumHex : Nat → Nat
  | 0 => 0
  | n + 1 => sumHex n + (3 * n * n + 3 * n + 1)

def sumQuartLayer : Nat → Nat
  | 0 => 0
  | n + 1 => sumQuartLayer n + (4 * n * n * n + 6 * n * n + 4 * n + 1)

/-- Theorem 1: Universal Galileo odd-sum law Σ_{k=0}^{n-1} (2k + 1) = n^2 ∀ n ∈ N! -/
theorem sum_first_n_odds_eq_square_all_n (n : Nat) :
    sumOdd n = n * n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumOdd]; grind

/-- Theorem 2: Universal centered-hexagonal sum Σ_{k=0}^{n-1} (3k^2 + 3k + 1) = n^3 ∀ n ∈ N! -/
theorem sum_centered_hex_eq_cube_all_n (n : Nat) :
    sumHex n = n * n * n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumHex]; grind

/-- Theorem 3: Universal 4D hypercube-shell sum Σ_{k=0}^{n-1} (4k^3 + 6k^2 + 4k + 1) = n^4 ∀ n ∈ N! -/
theorem sum_quartic_layer_eq_fourth_power_all_n (n : Nat) :
    sumQuartLayer n = n * n * n * n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [sumQuartLayer]; grind

end D4DiscreteDiscreteDiscreteOddSumSquareAndCenteredHexCubeAllNBridge
