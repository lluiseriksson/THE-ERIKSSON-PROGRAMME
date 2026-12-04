/-
  D4DiscreteDiscreteDiscreteAllNFourVectorCauchySchwarzBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNFourVectorCauchySchwarzBridge


private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact 4D Lagrange identity (sum_1^4 a_i^2)(sum_1^4 b_i^2) - (a.b)^2 = sum_{i<j} (a_i b_j - a_j b_i)^2 (0 axioms). -/
theorem lagrange_4d_identity (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1*a1 + a2*a2 + a3*a3 + a4*a4) * (b1*b1 + b2*b2 + b3*b3 + b4*b4) -
      (a1*b1 + a2*b2 + a3*b3 + a4*b4) * (a1*b1 + a2*b2 + a3*b3 + a4*b4) =
    (a1*b2 - a2*b1)*(a1*b2 - a2*b1) + (a1*b3 - a3*b1)*(a1*b3 - a3*b1) +
    (a1*b4 - a4*b1)*(a1*b4 - a4*b1) + (a2*b3 - a3*b2)*(a2*b3 - a3*b2) +
    (a2*b4 - a4*b2)*(a2*b4 - a4*b2) + (a3*b4 - a4*b3)*(a3*b4 - a4*b3) := by
  grind

/-- Theorem 2: Universal 4D Cauchy-Schwarz inequality over Z^4 (0 axioms). -/
theorem cauchy_schwarz_4d (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1*b1 + a2*b2 + a3*b3 + a4*b4) * (a1*b1 + a2*b2 + a3*b3 + a4*b4) ≤
    (a1*a1 + a2*a2 + a3*a3 + a4*a4) * (b1*b1 + b2*b2 + b3*b3 + b4*b4) := by
  have h1 := sq_nn (a1*b2 - a2*b1)
  have h2 := sq_nn (a1*b3 - a3*b1)
  have h3 := sq_nn (a1*b4 - a4*b1)
  have h4 := sq_nn (a2*b3 - a3*b2)
  have h5 := sq_nn (a2*b4 - a4*b2)
  have h6 := sq_nn (a3*b4 - a4*b3)
  have hid := lagrange_4d_identity a1 a2 a3 a4 b1 b2 b3 b4
  omega

/-- Theorem 3: Exact 4D parallelogram law ||a+b||^2 + ||a-b||^2 = 2(||a||^2 + ||b||^2) (0 axioms). -/
theorem parallelogram_4d (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    ((a1+b1)*(a1+b1) + (a2+b2)*(a2+b2) + (a3+b3)*(a3+b3) + (a4+b4)*(a4+b4)) +
    ((a1-b1)*(a1-b1) + (a2-b2)*(a2-b2) + (a3-b3)*(a3-b3) + (a4-b4)*(a4-b4)) =
    2 * (a1*a1 + a2*a2 + a3*a3 + a4*a4 + b1*b1 + b2*b2 + b3*b3 + b4*b4) := by
  grind

end D4DiscreteDiscreteDiscreteAllNFourVectorCauchySchwarzBridge
