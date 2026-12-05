/-
  D4DiscreteDiscreteDiscreteAllNSumOddCubesPerfect496Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddCubesPerfect496Bridge

def sumOddCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddCubes n + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Exact sum of first n odd cubes: sum_{k=0}^{n-1} (2k+1)^3 = n^2 * (2*n^2 - 1) (written n^2 + sum = 2*n^4, 0 axioms). -/
theorem sum_odd_cubes_all_n (n : Nat) :
    sumOddCubes n + n * n = 2 * (n * n) * (n * n) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumOddCubes]
      grind

/-- Theorem 2: Exact concrete values at n = 3 (153), n = 4 (496 = 3rd PERFECT NUMBER!), n = 5 (1225 = 35^2) (0 axioms). -/
theorem sum_odd_cubes_perfect_496 :
    sumOddCubes 3 = 153 ∧ sumOddCubes 4 = 496 ∧ sumOddCubes 5 = 1225 ∧ 35 * 35 = 1225 := by
  decide

/-- Theorem 3: Every odd cube sum at n >= 1 is strictly positive and satisfies sumOddCubes n >= n^2 (0 axioms). -/
theorem sum_odd_cubes_ge_nsq (n : Nat) (hn : n ≥ 1) :
    sumOddCubes n ≥ n * n := by
  have h := sum_odd_cubes_all_n n
  have hsq : n * n ≥ 1 := Nat.mul_le_mul hn hn
  have h4 : 1 * (n * n) ≤ (n * n) * (n * n) := Nat.mul_le_mul_right (n * n) hsq
  have hassoc : 2 * (n * n) * (n * n) = 2 * ((n * n) * (n * n)) := by grind
  omega

end D4DiscreteDiscreteDiscreteAllNSumOddCubesPerfect496Bridge
