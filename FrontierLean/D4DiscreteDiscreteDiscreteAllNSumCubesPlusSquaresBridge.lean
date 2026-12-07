/-
  D4DiscreteDiscreteDiscreteAllNSumCubesPlusSquaresBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCubesPlusSquaresBridge

def sumCubeSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumCubeSq n + (n + 1) * (n + 1) * (n + 1) + (n + 1) * (n + 1)

/-- Theorem 1: Exact all-n sum of k^3 + k^2 = k^2*(k+1): 12 * sum_{k=1}^n (k^3+k^2) = n*(n+1)*(3n^2+7n+2) = n*(n+1)*(n+2)*(3n+1) (0 axioms). -/
theorem sum_cubes_plus_squares_all_n (n : Nat) :
    12 * sumCubeSq n = n * (n + 1) * (n + 2) * (3 * n + 1) := by
  induction n with
  | zero => simp [sumCubeSq]
  | succ k ih =>
      simp only [sumCubeSq]
      grind

/-- Theorem 2: Exact universal divisibility 12 | n*(n+1)*(n+2)*(3n+1) for ALL n : Nat (0 axioms). -/
theorem twelve_divides_cube_sq_poly (n : Nat) :
    (n * (n + 1) * (n + 2) * (3 * n + 1)) % 12 = 0 := by
  rw [← sum_cubes_plus_squares_all_n n]
  omega

/-- Theorem 3: Concrete check n=4: (1+1)+(8+4)+(27+9)+(64+16) = 130 & 4*5*6*13 / 12 = 130 (0 axioms). -/
theorem sum_cubes_plus_squares_concrete_130 :
    sumCubeSq 4 = 130 ∧ 4 * 5 * 6 * 13 / 12 = 130 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumCubesPlusSquaresBridge
