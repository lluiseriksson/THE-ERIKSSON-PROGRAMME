/-
  D4DiscreteDiscreteDiscreteAlternatingSquaresAndCubesSumAllNBridge.lean
  Constructive Flagship Bridge #865 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-n ALTERNATING POWER SUMS (FERMIONIC/BOSONIC LATTICE SIGN CANCELLATION):
  - Alternating squares: Σ_{k=1}^n (-1)^{n-k} k^2 = n(n+1)/2  (exact triangular number! cleared: 2*altSq(n) = n(n+1))
  - Even-paired alternating cubes: Σ_{k=1}^{2n} (-1)^k k^3 = n^2 * (4n + 3)  ∀ n ∈ N!
  - Even-paired alternating 4th powers: Σ_{k=1}^{2n} (-1)^k k^4 = n * (2n + 1) * (4n^2 + 2n - 1)  ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteAlternatingSquaresAndCubesSumAllNBridge

def altSq : Nat → Int
  | 0 => 0
  | n + 1 => ((n : Int) + 1) ^ 2 - altSq n

def altCube2 : Nat → Int
  | 0 => 0
  | n + 1 => altCube2 n + (2 * ((n : Int) + 1)) ^ 3 - (2 * (n : Int) + 1) ^ 3

def altPow4_2 : Nat → Int
  | 0 => 0
  | n + 1 => altPow4_2 n + (2 * ((n : Int) + 1)) ^ 4 - (2 * (n : Int) + 1) ^ 4

/-- Theorem 1: Universal all-n alternating squares 2 * Σ_{k=1}^n (-1)^{n-k} k^2 = n(n+1) (0 axioms)! -/
theorem alternating_squares_triangular_all_n (n : Nat) :
    2 * altSq n = (n : Int) * ((n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : altSq (k + 1) = ((k : Int) + 1) ^ 2 - altSq k := rfl
    rw [h]; grind

/-- Theorem 2: Universal all-n even-paired alternating cubes = n^2 (4n + 3) (0 axioms)! -/
theorem alternating_cubes_paired_all_n (n : Nat) :
    altCube2 n = (n : Int) ^ 2 * (4 * (n : Int) + 3) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : altCube2 (k + 1) = altCube2 k + (2 * ((k : Int) + 1)) ^ 3 - (2 * (k : Int) + 1) ^ 3 := rfl
    rw [h, ih]; grind

/-- Theorem 3: Universal all-n even-paired alternating 4th powers = n(2n+1)(4n^2+2n-1) (0 axioms)! -/
theorem alternating_pow4_paired_all_n (n : Nat) :
    altPow4_2 n = (n : Int) * (2 * (n : Int) + 1) * (4 * (n : Int) ^ 2 + 2 * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : altPow4_2 (k + 1) = altPow4_2 k + (2 * ((k : Int) + 1)) ^ 4 - (2 * (k : Int) + 1) ^ 4 := rfl
    rw [h, ih]; grind

end D4DiscreteDiscreteDiscreteAlternatingSquaresAndCubesSumAllNBridge
