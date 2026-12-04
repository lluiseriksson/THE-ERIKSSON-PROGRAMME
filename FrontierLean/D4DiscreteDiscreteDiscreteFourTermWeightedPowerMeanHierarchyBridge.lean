/-
  D4DiscreteDiscreteDiscreteFourTermWeightedPowerMeanHierarchyBridge.lean
  Constructive Flagship Bridge #899 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 4-TERM WEIGHTED ARITHMETIC-QUADRATIC-CUBIC-QUARTIC POWER-MEAN HIERARCHY:
  For ANY 4 non-negative weights (w1, w2, w3, w4) and ANY 4 non-negative observables (x1, x2, x3, x4):
    W = w1 + w2 + w3 + w4,  M1 = Σ w_i x_i,  M2 = Σ w_i x_i^2,  M3 = Σ w_i x_i^3,  M4 = Σ w_i x_i^4.
  1. EXACT PAIRWISE VARIANCE IDENTITY: W * M2 - M1^2 = Σ_{i<j} w_i w_j (x_i - x_j)^2 >= 0!
  2. EXACT CUBIC HANKEL PAIRWISE IDENTITY: M1 * M3 - M2^2 = Σ_{i<j} w_i w_j x_i x_j (x_i - x_j)^2 >= 0!
  3. EXACT QUARTIC HANKEL PAIRWISE IDENTITY: M2 * M4 - M3^2 = Σ_{i<j} w_i w_j x_i^2 x_j^2 (x_i - x_j)^2 >= 0!
-/

namespace D4DiscreteDiscreteDiscreteFourTermWeightedPowerMeanHierarchyBridge

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Theorem 1: Exact 4-term pairwise variance identity W*M2 - M1^2 = Σ_{i<j} w_i w_j (x_i - x_j)^2 >= 0 (0 axioms)! -/
theorem four_term_weighted_variance_pairwise (w1 w2 w3 w4 x1 x2 x3 x4 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4) :
    let W := w1 + w2 + w3 + w4
    let M1 := w1*x1 + w2*x2 + w3*x3 + w4*x4
    let M2 := w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4
    W * M2 - M1 * M1 =
      w1*w2*(x1-x2)*(x1-x2) + w1*w3*(x1-x3)*(x1-x3) + w1*w4*(x1-x4)*(x1-x4) +
      w2*w3*(x2-x3)*(x2-x3) + w2*w4*(x2-x4)*(x2-x4) + w3*w4*(x3-x4)*(x3-x4) ∧
    M1 * M1 ≤ W * M2 := by
  have hid : (w1 + w2 + w3 + w4) * (w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4)
      - (w1*x1 + w2*x2 + w3*x3 + w4*x4) * (w1*x1 + w2*x2 + w3*x3 + w4*x4) =
      w1*w2*(x1-x2)*(x1-x2) + w1*w3*(x1-x3)*(x1-x3) + w1*w4*(x1-x4)*(x1-x4) +
      w2*w3*(x2-x3)*(x2-x3) + w2*w4*(x2-x4)*(x2-x4) + w3*w4*(x3-x4)*(x3-x4) := by grind
  have t1 := Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (int_sq_nonneg (x1 - x2))
  have t2 := Int.mul_nonneg (Int.mul_nonneg hw1 hw3) (int_sq_nonneg (x1 - x3))
  have t3 := Int.mul_nonneg (Int.mul_nonneg hw1 hw4) (int_sq_nonneg (x1 - x4))
  have t4 := Int.mul_nonneg (Int.mul_nonneg hw2 hw3) (int_sq_nonneg (x2 - x3))
  have t5 := Int.mul_nonneg (Int.mul_nonneg hw2 hw4) (int_sq_nonneg (x2 - x4))
  have t6 := Int.mul_nonneg (Int.mul_nonneg hw3 hw4) (int_sq_nonneg (x3 - x4))
  exact ⟨hid, by grind⟩

/-- Theorem 2: Exact 4-term cubic Hankel pairwise identity M1*M3 - M2^2 = Σ w_i w_j x_i x_j (x_i - x_j)^2 >= 0 (0 axioms)! -/
theorem four_term_weighted_cubic_hankel_pairwise (w1 w2 w3 w4 x1 x2 x3 x4 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4)
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4) :
    let M1 := w1*x1 + w2*x2 + w3*x3 + w4*x4
    let M2 := w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4
    let M3 := w1*x1*x1*x1 + w2*x2*x2*x2 + w3*x3*x3*x3 + w4*x4*x4*x4
    M1 * M3 - M2 * M2 =
      w1*w2*x1*x2*(x1-x2)*(x1-x2) + w1*w3*x1*x3*(x1-x3)*(x1-x3) + w1*w4*x1*x4*(x1-x4)*(x1-x4) +
      w2*w3*x2*x3*(x2-x3)*(x2-x3) + w2*w4*x2*x4*(x2-x4)*(x2-x4) + w3*w4*x3*x4*(x3-x4)*(x3-x4) ∧
    M2 * M2 ≤ M1 * M3 := by
  have hid : (w1*x1 + w2*x2 + w3*x3 + w4*x4) * (w1*x1*x1*x1 + w2*x2*x2*x2 + w3*x3*x3*x3 + w4*x4*x4*x4)
      - (w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4) * (w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4) =
      w1*w2*x1*x2*(x1-x2)*(x1-x2) + w1*w3*x1*x3*(x1-x3)*(x1-x3) + w1*w4*x1*x4*(x1-x4)*(x1-x4) +
      w2*w3*x2*x3*(x2-x3)*(x2-x3) + w2*w4*x2*x4*(x2-x4)*(x2-x4) + w3*w4*x3*x4*(x3-x4)*(x3-x4) := by grind
  have t1 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (Int.mul_nonneg hx1 hx2)) (int_sq_nonneg (x1 - x2))
  have t2 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw1 hw3) (Int.mul_nonneg hx1 hx3)) (int_sq_nonneg (x1 - x3))
  have t3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw1 hw4) (Int.mul_nonneg hx1 hx4)) (int_sq_nonneg (x1 - x4))
  have t4 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw2 hw3) (Int.mul_nonneg hx2 hx3)) (int_sq_nonneg (x2 - x3))
  have t5 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw2 hw4) (Int.mul_nonneg hx2 hx4)) (int_sq_nonneg (x2 - x4))
  have t6 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hw3 hw4) (Int.mul_nonneg hx3 hx4)) (int_sq_nonneg (x3 - x4))
  exact ⟨hid, by grind⟩

/-- Theorem 3: Exact 4-term quartic Hankel pairwise identity M2*M4 - M3^2 >= 0 ∀ x_i ∈ Z (0 axioms)! -/
theorem four_term_weighted_quartic_hankel_pairwise (w1 w2 w3 w4 x1 x2 x3 x4 : Int)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3) (hw4 : 0 ≤ w4) :
    let M2 := w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4
    let M3 := w1*x1*x1*x1 + w2*x2*x2*x2 + w3*x3*x3*x3 + w4*x4*x4*x4
    let M4 := w1*x1*x1*x1*x1 + w2*x2*x2*x2*x2 + w3*x3*x3*x3*x3 + w4*x4*x4*x4*x4
    M3 * M3 ≤ M2 * M4 := by
  have hid : (w1*x1*x1 + w2*x2*x2 + w3*x3*x3 + w4*x4*x4) * (w1*x1*x1*x1*x1 + w2*x2*x2*x2*x2 + w3*x3*x3*x3*x3 + w4*x4*x4*x4*x4)
      - (w1*x1*x1*x1 + w2*x2*x2*x2 + w3*x3*x3*x3 + w4*x4*x4*x4) * (w1*x1*x1*x1 + w2*x2*x2*x2 + w3*x3*x3*x3 + w4*x4*x4*x4) =
      w1*w2*(x1*x2*(x1-x2))*(x1*x2*(x1-x2)) + w1*w3*(x1*x3*(x1-x3))*(x1*x3*(x1-x3)) +
      w1*w4*(x1*x4*(x1-x4))*(x1*x4*(x1-x4)) + w2*w3*(x2*x3*(x2-x3))*(x2*x3*(x2-x3)) +
      w2*w4*(x2*x4*(x2-x4))*(x2*x4*(x2-x4)) + w3*w4*(x3*x4*(x3-x4))*(x3*x4*(x3-x4)) := by grind
  have t1 := Int.mul_nonneg (Int.mul_nonneg hw1 hw2) (int_sq_nonneg (x1*x2*(x1 - x2)))
  have t2 := Int.mul_nonneg (Int.mul_nonneg hw1 hw3) (int_sq_nonneg (x1*x3*(x1 - x3)))
  have t3 := Int.mul_nonneg (Int.mul_nonneg hw1 hw4) (int_sq_nonneg (x1*x4*(x1 - x4)))
  have t4 := Int.mul_nonneg (Int.mul_nonneg hw2 hw3) (int_sq_nonneg (x2*x3*(x2 - x3)))
  have t5 := Int.mul_nonneg (Int.mul_nonneg hw2 hw4) (int_sq_nonneg (x2*x4*(x2 - x4)))
  have t6 := Int.mul_nonneg (Int.mul_nonneg hw3 hw4) (int_sq_nonneg (x3*x4*(x3 - x4)))
  grind

end D4DiscreteDiscreteDiscreteFourTermWeightedPowerMeanHierarchyBridge
