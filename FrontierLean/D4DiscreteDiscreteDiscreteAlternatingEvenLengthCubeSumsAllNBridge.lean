/-
  D4DiscreteDiscreteDiscreteAlternatingEvenLengthCubeSumsAllNBridge.lean
  Constructive Flagship Bridge #627 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Alternating Even-Length Power Summations (Staggered-Fermion Lattice Oscillatory Sums):
  - Exact alternating linear sum: Σ_{k=1}^{2n} (-1)^k * k = n   ∀ n ∈ N!
  - Exact alternating square sum: Σ_{k=1}^{2n} (-1)^k * k^2 = n * (2 n + 1)   ∀ n ∈ N!
  - Exact alternating cube sum:   Σ_{k=1}^{2n} (-1)^k * k^3 = n^2 * (4 n + 3) ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteAlternatingEvenLengthCubeSumsAllNBridge

def altEvenLin : Nat → Int
  | 0 => 0
  | n + 1 => altEvenLin n + (((2 * (n + 1) : Nat) : Int) - ((2 * n + 1 : Nat) : Int))

def altEvenSq : Nat → Int
  | 0 => 0
  | n + 1 =>
    let e := ((2 * (n + 1) : Nat) : Int)
    let o := ((2 * n + 1 : Nat) : Int)
    altEvenSq n + (e * e - o * o)

def altEvenCube : Nat → Int
  | 0 => 0
  | n + 1 =>
    let e := ((2 * (n + 1) : Nat) : Int)
    let o := ((2 * n + 1 : Nat) : Int)
    altEvenCube n + (e * e * e - o * o * o)

/-- Theorem 1: Universal alternating linear sum Σ_{k=1}^{2n} (-1)^k k = n ∀ n ∈ N! -/
theorem alternating_even_linear_sum_all_n (n : Nat) :
    altEvenLin n = (n : Int) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [altEvenLin]; omega

/-- Theorem 2: Universal alternating square sum Σ_{k=1}^{2n} (-1)^k k^2 = n * (2 n + 1) ∀ n ∈ N! -/
theorem alternating_even_square_sum_all_n (n : Nat) :
    altEvenSq n = (n : Int) * (2 * (n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have h2 : ((2 * (m + 1) : Nat) : Int) = 2 * (m : Int) + 2 := by omega
    have h1 : ((2 * m + 1 : Nat) : Int) = 2 * (m : Int) + 1 := by omega
    simp only [altEvenSq]
    rw [ih, hc, h2, h1]; grind

/-- Theorem 3: Universal alternating cube sum Σ_{k=1}^{2n} (-1)^k k^3 = n^2 * (4 n + 3) ∀ n ∈ N! -/
theorem alternating_even_cube_sum_all_n (n : Nat) :
    altEvenCube n = (n : Int) * (n : Int) * (4 * (n : Int) + 3) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have h2 : ((2 * (m + 1) : Nat) : Int) = 2 * (m : Int) + 2 := by omega
    have h1 : ((2 * m + 1 : Nat) : Int) = 2 * (m : Int) + 1 := by omega
    simp only [altEvenCube]
    rw [ih, hc, h2, h1]; grind

end D4DiscreteDiscreteDiscreteAlternatingEvenLengthCubeSumsAllNBridge
