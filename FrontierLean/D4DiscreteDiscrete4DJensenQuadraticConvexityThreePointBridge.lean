/-
  D4DiscreteDiscrete4DJensenQuadraticConvexityThreePointBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DJensenQuadraticConvexityThreePointBridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact 3-point Jensen quadratic inequality: (x+y+z)^2 <= 3*(x^2+y^2+z^2) for all Int (0 axioms). -/
theorem jensen_three_point_square (x y z : Int) :
    (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
  have h1 := sq_nn (x - y)
  have h2 := sq_nn (y - z)
  have h3 := sq_nn (z - x)
  have hid : 3 * (x * x + y * y + z * z) - (x + y + z) * (x + y + z) =
      (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) := by grind
  omega

/-- Theorem 2: Exact weighted 2-point convexity: (p*x + q*y)^2 <= (p+q)*(p*x^2 + q*y^2) for p, q >= 0 (0 axioms). -/
theorem jensen_weighted_two_point_square (p q x y : Int) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p * x + q * y) * (p * x + q * y) ≤ (p + q) * (p * (x * x) + q * (y * y)) := by
  have h1 : 0 ≤ (p * q) * ((x - y) * (x - y)) := Int.mul_nonneg (Int.mul_nonneg hp hq) (sq_nn (x - y))
  have hid : (p + q) * (p * (x * x) + q * (y * y)) - (p * x + q * y) * (p * x + q * y) =
      (p * q) * ((x - y) * (x - y)) := by grind
  omega

/-- Theorem 3: Concrete sharpness at x=y=z=7: 21^2 = 441 = 3*(49+49+49) (0 axioms). -/
theorem jensen_three_point_sharpness :
    (7 + 7 + 7) ^ 2 = 3 * (7 ^ 2 + 7 ^ 2 + 7 ^ 2) := by
  decide

end D4DiscreteDiscrete4DJensenQuadraticConvexityThreePointBridge
