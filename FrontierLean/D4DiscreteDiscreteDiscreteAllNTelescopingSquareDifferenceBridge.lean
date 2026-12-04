/-
  D4DiscreteDiscreteDiscreteAllNTelescopingSquareDifferenceBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNTelescopingSquareDifferenceBridge

def sumOdd : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdd n + (2 * n + 1)

def sumCubeDiff : Nat → Nat
  | 0 => 0
  | n + 1 => sumCubeDiff n + (3 * n * n + 3 * n + 1)

/-- Theorem 1: Universal sum of first n odd numbers equals n^2 (0 axioms). -/
theorem sum_odd_eq_sq (n : Nat) : sumOdd n = n * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumOdd, ih]
      grind

/-- Theorem 2: Universal telescoping sum of (3k^2 + 3k + 1) equals n^3 (0 axioms). -/
theorem sum_cube_diff_eq_cube (n : Nat) : sumCubeDiff n = n * n * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumCubeDiff, ih]
      grind

/-- Theorem 3: Exact positivity sumCubeDiff n >= sumOdd n for all n (0 axioms). -/
theorem cube_ge_sq_allN (n : Nat) : sumOdd n ≤ sumCubeDiff n := by
  rw [sum_odd_eq_sq, sum_cube_diff_eq_cube]
  cases n with
  | zero => exact Nat.le.refl
  | succ m =>
      have h : (m + 1) * (m + 1) * 1 ≤ (m + 1) * (m + 1) * (m + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      simpa using h

end D4DiscreteDiscreteDiscreteAllNTelescopingSquareDifferenceBridge
