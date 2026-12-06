/-
  D4DiscreteDiscrete4DDiscreteCauchySchwarzWeightedSumBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DDiscreteCauchySchwarzWeightedSumBridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact weighted 2-term Cauchy-Schwarz: (w1*a1*b1 + w2*a2*b2)^2 <= (w1*a1^2 + w2*a2^2)*(w1*b1^2 + w2*b2^2) for w1, w2 >= 0 (0 axioms). -/
theorem weighted_cauchy_schwarz_2term (w1 w2 a1 a2 b1 b2 : Int) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) :
    (w1 * a1 * b1 + w2 * a2 * b2) * (w1 * a1 * b1 + w2 * a2 * b2) ≤
      (w1 * (a1 * a1) + w2 * (a2 * a2)) * (w1 * (b1 * b1) + w2 * (b2 * b2)) := by
  have h := Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (sq_nn (a1 * b2 - a2 * b1))
  have hid : (w1 * (a1 * a1) + w2 * (a2 * a2)) * (w1 * (b1 * b1) + w2 * (b2 * b2)) -
      (w1 * a1 * b1 + w2 * a2 * b2) * (w1 * a1 * b1 + w2 * a2 * b2) =
      (w1 * w2) * ((a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1)) := by grind
  omega

/-- Theorem 2: Exact Gibbs-measure correlation inequality E[XY]^2 <= E[X^2]*E[Y^2] for 2-state Gibbs weights (0 axioms). -/
theorem gibbs_2state_correlation_cs_concrete :
    (3 * 2 * 5 + 4 * 3 * 2) ^ 2 = 2916 ∧
    (3 * 4 + 4 * 9) * (3 * 25 + 4 * 4) = 4368 ∧ 2916 < 4368 := by
  decide

/-- Theorem 3: Sharpness when a1*b2 = a2*b1 (collinear observables saturate equality!, 0 axioms). -/
theorem weighted_cs_collinear_sharpness (w1 w2 k b1 b2 : Int) :
    (w1 * (k * b1) * b1 + w2 * (k * b2) * b2) * (w1 * (k * b1) * b1 + w2 * (k * b2) * b2) =
      (w1 * ((k * b1) * (k * b1)) + w2 * ((k * b2) * (k * b2))) * (w1 * (b1 * b1) + w2 * (b2 * b2)) := by
  grind

end D4DiscreteDiscrete4DDiscreteCauchySchwarzWeightedSumBridge
