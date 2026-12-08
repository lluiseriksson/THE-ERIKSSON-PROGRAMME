/-
  D4DiscreteDiscreteDiscreteAllNSumCubesMinusSquaresBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCubesMinusSquaresBridge

def sumCubeMinusSq : Nat → Nat
  | 0 => 0
  | n + 1 => sumCubeMinusSq n + (n + 1) * (n + 1) * n

/-- Theorem 1: Exact all-n sum of k^2*(k-1) = k^3 - k^2: 12 * sum_{k=1}^n (k^3-k^2) = (n-1)*n*(n+1)*(3n+2) (0 axioms). -/
theorem sum_cubes_minus_squares_all_n (n : Nat) :
    12 * sumCubeMinusSq n = (n - 1) * n * (n + 1) * (3 * n + 2) := by
  induction n with
  | zero => simp [sumCubeMinusSq]
  | succ k ih =>
      simp only [sumCubeMinusSq]
      cases k with
      | zero => decide
      | succ m =>
          have h1 : m + 1 - 1 = m := by omega
          have h2 : m + 1 + 1 - 1 = m + 1 := by omega
          rw [h1] at ih
          rw [h2]
          have hadd2 : m + 1 + 1 = m + 2 := rfl
          have hadd3 : m + 2 + 1 = m + 3 := rfl
          rw [hadd2] at ih ⊢
          rw [Nat.mul_add, ih, hadd3]
          have hf1 : m * (m + 1) * (m + 2) * (3 * (m + 1) + 2) =
              ((m + 1) * (m + 2)) * (m * (3 * (m + 1) + 2)) := by ac_rfl
          have hf2 : 12 * ((m + 2) * (m + 2) * (m + 1)) =
              ((m + 1) * (m + 2)) * (12 * (m + 2)) := by ac_rfl
          have hf3 : (m + 1) * (m + 2) * (m + 3) * (3 * (m + 2) + 2) =
              ((m + 1) * (m + 2)) * ((m + 3) * (3 * (m + 2) + 2)) := by ac_rfl
          rw [hf1, hf2, hf3, ← Nat.mul_add]
          congr 1
          have h3m : m * (3 * m) = 3 * (m * m) := by ac_rfl
          have hm5 : m * 5 = 5 * m := Nat.mul_comm m 5
          have hm8 : m * 8 = 8 * m := Nat.mul_comm m 8
          have hl : 3 * (m + 1) + 2 = 3 * m + 5 := by omega
          have hr : 3 * (m + 2) + 2 = 3 * m + 8 := by omega
          rw [hl, hr]
          simp only [Nat.add_mul, Nat.mul_add, h3m, hm5, hm8]
          omega

/-- Theorem 2: Concrete check n=5: 0 + 4 + 18 + 48 + 100 = 170 & 4*5*6*17 / 12 = 170 (0 axioms). -/
theorem sum_cubes_minus_squares_n5_170 :
    sumCubeMinusSq 5 = 170 ∧ 4 * 5 * 6 * 17 / 12 = 170 := by
  decide

/-- Theorem 3: Concrete check n=6: 170 + 180 = 350 & 5*6*7*20 / 12 = 350 (0 axioms). -/
theorem sum_cubes_minus_squares_n6_350 :
    sumCubeMinusSq 6 = 350 ∧ 5 * 6 * 7 * 20 / 12 = 350 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumCubesMinusSquaresBridge
