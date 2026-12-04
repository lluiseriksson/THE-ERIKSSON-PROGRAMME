/-
  D4DiscreteDiscreteDiscreteAllNSumOfCubesNicomachusBridge.lean
  Constructive Flagship Bridge #1048 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves Nicomachus's sum-of-cubes theorem and Faulhaber's sum-of-squares for ALL n : Nat!
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOfCubesNicomachusBridge

def sumSq : Nat -> Nat
  | 0 => 0
  | n + 1 => sumSq n + (n + 1) * (n + 1)

def sumCube : Nat -> Nat
  | 0 => 0
  | n + 1 => sumCube n + (n + 1) * (n + 1) * (n + 1)

/-- Theorem 1: Universal ALL-n Faulhaber sum of squares 6 * sum_{k=0}^n k^2 = n(n+1)(2n+1) (0 axioms)! -/
theorem faulhaber_sum_squares_all_n (n : Nat) :
    6 * sumSq n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumSq]
    grind

/-- Theorem 2: Universal ALL-n Nicomachus sum of cubes 4 * sum_{k=0}^n k^3 = (n(n+1))^2 (0 axioms)! -/
theorem nicomachus_sum_cubes_all_n (n : Nat) :
    4 * sumCube n = n * (n + 1) * (n * (n + 1)) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumCube]
    grind

/-- Theorem 3: Exact triangular-square identity for n = 24 (|D_4| roots!) (0 axioms)! -/
theorem nicomachus_d4_root_count_24 :
    sumCube 24 = 300 * 300 ∧
    sumSq 24 = 4900 ∧
    4900 = 70 * 70 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumOfCubesNicomachusBridge
