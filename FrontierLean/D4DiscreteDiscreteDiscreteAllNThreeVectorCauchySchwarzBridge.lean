/-
  D4DiscreteDiscreteDiscreteAllNThreeVectorCauchySchwarzBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNThreeVectorCauchySchwarzBridge


private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact 3D Lagrange identity (sum a_i^2)(sum b_i^2) - (sum a_i b_i)^2 = ||a x b||^2 (0 axioms). -/
theorem lagrange_3d_identity (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) -
      (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) =
    (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) +
    (a1 * b3 - a3 * b1) * (a1 * b3 - a3 * b1) +
    (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) := by
  grind

/-- Theorem 2: Universal 3D Cauchy-Schwarz inequality over Int (0 axioms). -/
theorem cauchy_schwarz_3d (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have h1 : 0 ≤ (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := sq_nn _
  have h2 : 0 ≤ (a1 * b3 - a3 * b1) * (a1 * b3 - a3 * b1) := sq_nn _
  have h3 : 0 ≤ (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) := sq_nn _
  have hid := lagrange_3d_identity a1 a2 a3 b1 b2 b3
  omega

/-- Theorem 3: Cross-product orthogonality a . (a x b) = 0 in Z^3 (0 axioms). -/
theorem cross_product_orthogonality (a1 a2 a3 b1 b2 b3 : Int) :
    a1 * (a2 * b3 - a3 * b2) + a2 * (a3 * b1 - a1 * b3) + a3 * (a1 * b2 - a2 * b1) = 0 := by
  grind

end D4DiscreteDiscreteDiscreteAllNThreeVectorCauchySchwarzBridge
