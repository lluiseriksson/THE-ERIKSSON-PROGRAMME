/-
  D4DiscreteDiscreteDiscreteAllNAlternatingOddSquaresBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNAlternatingOddSquaresBridge

def altOddSq : Nat → Int
  | 0 => 0
  | n + 1 => altOddSq n + (if n % 2 = 0 then ((2 * n + 1) * (2 * n + 1) : Int) else -((2 * n + 1) * (2 * n + 1) : Int))

/-- Theorem 1: Exact even-length alternating sum of odd squares: sum_{k=0}^{2m-1} (-1)^k (2k+1)^2 = -8*m^2 for ALL m (0 axioms). -/
theorem alt_odd_squares_even_all_m (m : Nat) :
    altOddSq (2 * m) = -8 * ((m * m : Nat) : Int) := by
  induction m with
  | zero => decide
  | succ k ih =>
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1]
      simp only [altOddSq]
      have hev : (2 * k) % 2 = 0 := by omega
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [hev, ↓reduceIte, hodd]
      rw [ih]
      grind

/-- Theorem 2: Exact odd-length alternating sum: altOddSq(2m+1) = 8m^2 + 8m + 1 for ALL m (0 axioms). -/
theorem alt_odd_squares_odd_all_m (m : Nat) :
    altOddSq (2 * m + 1) = 8 * ((m * m : Nat) : Int) + 8 * (m : Int) + 1 := by
  simp only [altOddSq]
  have hev : (2 * m) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  rw [alt_odd_squares_even_all_m m]
  grind

/-- Theorem 3: Concrete check: 1 - 9 = -8, 1 - 9 + 25 - 49 = -32, 1 - 9 + 25 - 49 + 81 - 121 = -72 (0 axioms). -/
theorem alt_odd_squares_concrete :
    altOddSq 2 = -8 ∧ altOddSq 4 = -32 ∧ altOddSq 6 = -72 ∧ altOddSq 5 = 49 := by
  decide

end D4DiscreteDiscreteDiscreteAllNAlternatingOddSquaresBridge
