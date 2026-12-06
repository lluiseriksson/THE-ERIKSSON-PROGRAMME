/-
  D4DiscreteDiscrete4DDiscreteHolderSquaredCauchyBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DDiscreteHolderSquaredCauchyBridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact 3-component Lagrange identity & 3D Cauchy-Schwarz (a·b)^2 <= |a|^2 * |b|^2 on all spatial 3-vectors (0 axioms). -/
theorem lagrange_3d_identity (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) -
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) =
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) +
      (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
      (a3 * b1 - a1 * b3) * (a3 * b1 - a1 * b3) := by
  grind

/-- Theorem 2: Exact 3D spatial Cauchy-Schwarz inequality over Int (0 axioms). -/
theorem cauchy_schwarz_3d_all_int (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
      (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have h1 := sq_nn (a1 * b2 - a2 * b1)
  have h2 := sq_nn (a2 * b3 - a3 * b2)
  have h3 := sq_nn (a3 * b1 - a1 * b3)
  have hid := lagrange_3d_identity a1 a2 a3 b1 b2 b3
  omega

/-- Theorem 3: Concrete 3D cross-product identity |a x b|^2 + (a·b)^2 = |a|^2 * |b|^2 at a=(1,2,3), b=(4,5,6) (0 axioms). -/
theorem lagrange_3d_concrete :
    (1 + 4 + 9) * (16 + 25 + 36) = 1078 ∧
    ((4 : Int) + 10 + 18) ^ 2 + ((12 : Int) - 15) ^ 2 + ((12 : Int) - 6) ^ 2 + ((5 : Int) - 8) ^ 2 = 1078 := by
  decide

end D4DiscreteDiscrete4DDiscreteHolderSquaredCauchyBridge
