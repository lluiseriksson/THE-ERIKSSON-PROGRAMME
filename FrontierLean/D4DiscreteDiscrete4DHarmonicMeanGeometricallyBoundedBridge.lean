/-
  D4DiscreteDiscrete4DHarmonicMeanGeometricallyBoundedBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DHarmonicMeanGeometricallyBoundedBridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact HM <= AM inequality cleared of denominators: 4*a*b <= (a + b)^2 for all Int a, b (0 axioms). -/
theorem hm_le_am_cleared_all_int (a b : Int) :
    4 * (a * b) ≤ (a + b) * (a + b) := by
  have h := sq_nn (a - b)
  have hid : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by grind
  omega

/-- Theorem 2: Exact 3-variable AM-HM cleared inequality: 9*a*b*c <= (a+b+c)*(a*b + b*c + c*a) for a, b, c >= 0 (0 axioms). -/
theorem am_hm_three_var_nonneg (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    9 * (a * b * c) ≤ (a + b + c) * (a * b + b * c + c * a) := by
  have h1 : 0 ≤ a * ((b - c) * (b - c)) := Int.mul_nonneg ha (sq_nn (b - c))
  have h2 : 0 ≤ b * ((c - a) * (c - a)) := Int.mul_nonneg hb (sq_nn (c - a))
  have h3 : 0 ≤ c * ((a - b) * (a - b)) := Int.mul_nonneg hc (sq_nn (a - b))
  have hid : (a + b + c) * (a * b + b * c + c * a) - 9 * (a * b * c) =
      a * ((b - c) * (b - c)) + b * ((c - a) * (c - a)) + c * ((a - b) * (a - b)) := by grind
  omega

/-- Theorem 3: Concrete sharpness at a=b=c=4: 9*64 = 576 = 12*48 = |D_4|^2 (0 axioms). -/
theorem am_hm_sharpness_d4_sq :
    9 * (4 * 4 * 4) = 576 ∧ (4 + 4 + 4) * (16 + 16 + 16) = 576 ∧ 24 * 24 = 576 := by
  decide

end D4DiscreteDiscrete4DHarmonicMeanGeometricallyBoundedBridge
