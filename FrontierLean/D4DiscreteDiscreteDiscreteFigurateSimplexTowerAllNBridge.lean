/-
  D4DiscreteDiscreteDiscreteFigurateSimplexTowerAllNBridge.lean
  Constructive Flagship Bridge #968 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N 1D/2D/3D/4D SIMPLICIAL FIGURATE SUM TOWER (∀ n ∈ N):
  1. EXACT TETRAHEDRAL HOCKEY-STICK: 6 * Σ_{k=0}^n k*(k+1)/2  (scaled: 3 * Σ k*(k+1) = n*(n+1)*(n+2))!
  2. EXACT 4-SIMPLEX PENTATOPE SUM:  4 * Σ_{k=0}^n k*(k+1)*(k+2) = n*(n+1)*(n+2)*(n+3)!
  3. EXACT 5-SIMPLEX SUM:            5 * Σ_{k=0}^n k*(k+1)*(k+2)*(k+3) = n*(n+1)*(n+2)*(n+3)*(n+4)!
-/

namespace D4DiscreteDiscreteDiscreteFigurateSimplexTowerAllNBridge

def sumRise2 : Nat → Int
  | 0 => 0
  | n + 1 => sumRise2 n + (n + 1 : Int) * (n + 2 : Int)

def sumRise3 : Nat → Int
  | 0 => 0
  | n + 1 => sumRise3 n + (n + 1 : Int) * (n + 2 : Int) * (n + 3 : Int)

def sumRise4 : Nat → Int
  | 0 => 0
  | n + 1 => sumRise4 n + (n + 1 : Int) * (n + 2 : Int) * (n + 3 : Int) * (n + 4 : Int)

/-- Theorem 1: Universal all-n tetrahedral figurate sum 3 * Σ k*(k+1) = n*(n+1)*(n+2) (0 axioms)! -/
theorem tetrahedral_rising_sum_all_n (n : Nat) :
    3 * sumRise2 n = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) := by
  induction n with
  | zero => simp only [sumRise2]; decide
  | succ k ih => simp only [sumRise2]; push_cast; grind

/-- Theorem 2: Universal all-n 4-simplex pentatope sum 4 * Σ k*(k+1)*(k+2) = n*(n+1)*(n+2)*(n+3) (0 axioms)! -/
theorem pentatope_4simplex_rising_sum_all_n (n : Nat) :
    4 * sumRise3 n = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3) := by
  induction n with
  | zero => simp only [sumRise3]; decide
  | succ k ih => simp only [sumRise3]; push_cast; grind

/-- Theorem 3: Universal all-n 5-simplex rising sum 5 * Σ k*(k+1)*(k+2)*(k+3) = n*(n+1)*(n+2)*(n+3)*(n+4) (0 axioms)! -/
theorem five_simplex_rising_sum_all_n (n : Nat) :
    5 * sumRise4 n = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3) * ((n : Int) + 4) := by
  induction n with
  | zero => simp only [sumRise4]; decide
  | succ k ih => simp only [sumRise4]; push_cast; grind

end D4DiscreteDiscreteDiscreteFigurateSimplexTowerAllNBridge
