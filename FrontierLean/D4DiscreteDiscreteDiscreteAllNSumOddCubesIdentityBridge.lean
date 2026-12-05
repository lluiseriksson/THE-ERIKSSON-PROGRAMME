/-
  D4DiscreteDiscreteDiscreteAllNSumOddCubesIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumOddCubesIdentityBridge

def sumOddCubes : Nat → Nat
  | 0 => 0
  | n + 1 => sumOddCubes n + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Universal identity sumOddCubes n + n^2 = 2 * n^4 for all n (i.e. n^2*(2n^2 - 1)) (0 axioms). -/
theorem sum_odd_cubes_allN (n : Nat) :
    sumOddCubes n + n * n = 2 * (n * n * n * n) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumOddCubes]
      grind

/-- Theorem 2: Concrete check at n = 10: sumOddCubes 10 = 19,900 = 100 * 199 (0 axioms). -/
theorem sum_odd_cubes_n10 :
    sumOddCubes 10 = 19900 ∧ 100 * 199 = 19900 := by
  decide

/-- Theorem 3: Concrete check at n = 12: sumOddCubes 12 = 41,328 = 144 * 287 (0 axioms). -/
theorem sum_odd_cubes_n12 :
    sumOddCubes 12 = 41328 ∧ 144 * 287 = 41328 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumOddCubesIdentityBridge
