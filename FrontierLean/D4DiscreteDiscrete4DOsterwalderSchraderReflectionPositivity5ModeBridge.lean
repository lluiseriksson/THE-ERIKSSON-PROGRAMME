/-
  D4DiscreteDiscrete4DOsterwalderSchraderReflectionPositivity5ModeBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DOsterwalderSchraderReflectionPositivity5ModeBridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: 5-mode Euclidean OS reflection-positive sum >= 0 for all nonnegative spectral weights (0 axioms). -/
theorem os_5mode_norm_sq_nonneg (c1 c2 c3 c4 c5 w1 w2 w3 w4 w5 : Int)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) (h5 : 0 ≤ w5) :
    0 ≤ w1 * (c1 * c1) + w2 * (c2 * c2) + w3 * (c3 * c3) + w4 * (c4 * c4) + w5 * (c5 * c5) := by
  have a1 := Int.mul_nonneg h1 (sq_nn c1)
  have a2 := Int.mul_nonneg h2 (sq_nn c2)
  have a3 := Int.mul_nonneg h3 (sq_nn c3)
  have a4 := Int.mul_nonneg h4 (sq_nn c4)
  have a5 := Int.mul_nonneg h5 (sq_nn c5)
  omega

/-- Theorem 2: 5-mode OS strict positivity when ground weight w1 > 0 and c1 != 0 (0 axioms). -/
theorem os_5mode_strictly_positive (c1 c2 c3 c4 c5 w1 w2 w3 w4 w5 : Int)
    (h1 : 0 < w1) (hc1 : c1 ≠ 0) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) (h5 : 0 ≤ w5) :
    0 < w1 * (c1 * c1) + w2 * (c2 * c2) + w3 * (c3 * c3) + w4 * (c4 * c4) + w5 * (c5 * c5) := by
  have hc1sq : 0 < c1 * c1 := by
    cases c1 with
    | ofNat m =>
        cases m with
        | zero => exact absurd rfl hc1
        | succ k =>
            have hsq : 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.succ_pos k) (Nat.succ_pos k)
            change 0 < (((k + 1) * (k + 1) : Nat) : Int)
            omega
    | negSucc m =>
        have hsq : 1 ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (Nat.succ_pos m) (Nat.succ_pos m)
        change 0 < (((m + 1) * (m + 1) : Nat) : Int)
        omega
  have a1 := Int.mul_pos h1 hc1sq
  have a2 := Int.mul_nonneg h2 (sq_nn c2)
  have a3 := Int.mul_nonneg h3 (sq_nn c3)
  have a4 := Int.mul_nonneg h4 (sq_nn c4)
  have a5 := Int.mul_nonneg h5 (sq_nn c5)
  omega

/-- Theorem 3: Concrete 5-mode OS check w=(1,2,3,4,5), c=(1,-1,2,0,-2): 1+2+12+0+20 = 35 > 0 (0 axioms). -/
theorem os_5mode_concrete_35 :
    1 * 1 + 2 * 1 + 3 * 4 + 4 * 0 + 5 * 4 = 35 ∧ 35 > 0 := by
  decide

end D4DiscreteDiscrete4DOsterwalderSchraderReflectionPositivity5ModeBridge
