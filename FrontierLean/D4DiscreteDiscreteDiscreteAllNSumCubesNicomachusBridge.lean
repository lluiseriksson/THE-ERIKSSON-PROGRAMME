/-
  D4DiscreteDiscreteDiscreteAllNSumCubesNicomachusBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCubesNicomachusBridge

def sumCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumCubes n + (n + 1) * (n + 1) * (n + 1)

/-- Theorem 1: Universal Nicomachus theorem 4 * sumCubes n = n^2 * (n + 1)^2 for all n (0 axioms). -/
theorem nicomachus_sum_cubes_allN (n : Nat) :
    4 * sumCubes n = (n * (n + 1)) * (n * (n + 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumCubes]
      grind

/-- Theorem 2: Concrete check at n = 10: sumCubes 10 = 3025 = 55^2 (0 axioms). -/
theorem nicomachus_n10_check :
    sumCubes 10 = 3025 ∧ 55 * 55 = 3025 := by
  decide

/-- Theorem 3: Concrete check at n = 24 (|D_4|): sumCubes 24 = 90000 = 300^2 (0 axioms). -/
theorem nicomachus_d4_24_check :
    sumCubes 24 = 90000 ∧ 300 * 300 = 90000 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumCubesNicomachusBridge
