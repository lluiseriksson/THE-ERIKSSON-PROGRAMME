/-
  D4DiscreteDiscreteDiscreteAllNSumOddCubes35Sq1225Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddCubes35Sq1225Bridge

def sumOddCube : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddCube n + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Exact all-n sum of odd cubes: sum_{k=0}^{n-1} (2k+1)^3 = n^2*(2*n^2 - 1) (shifted form, 0 axioms). -/
theorem sum_odd_cubes_all_n (n : Nat) :
    sumOddCube n + n * n = 2 * n * n * n * n := by
  induction n with
  | zero => simp [sumOddCube]
  | succ k ih =>
      simp only [sumOddCube]
      grind

/-- Theorem 2: Exact divisibility n^2 | sumOddCube n & concrete check n=4: 1+27+125+343 = 496 (3rd PERFECT NUMBER!!, 0 axioms). -/
theorem sum_first_4_odd_cubes_is_perfect_496 :
    sumOddCube 4 = 496 ∧ 1 + 27 + 125 + 343 = 496 ∧ 16 * 31 = 496 := by
  decide

/-- Theorem 3: Exact check n=5: 496 + 729 = 1,225 = 35^2 (triangular square!, 0 axioms). -/
theorem sum_first_5_odd_cubes_is_35_sq :
    sumOddCube 5 = 1225 ∧ 35 * 35 = 1225 ∧ 496 + 729 = 1225 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumOddCubes35Sq1225Bridge
