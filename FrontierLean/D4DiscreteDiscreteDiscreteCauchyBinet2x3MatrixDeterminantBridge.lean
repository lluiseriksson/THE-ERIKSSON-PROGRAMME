/-
  D4DiscreteDiscreteDiscreteCauchyBinet2x3MatrixDeterminantBridge.lean
  Constructive Flagship Bridge #394 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x3 Cauchy-Binet Determinant Identity over Z:
  For ANY 2x3 matrices A = [[a1, a2, a3], [b1, b2, b3]] and B = [[p1, p2, p3], [q1, q2, q3]]:
  - Exact Cauchy-Binet expansion:
    det(A B^T) = M_{12}(A) M_{12}(B) + M_{13}(A) M_{13}(B) + M_{23}(A) M_{23}(B),
  - Exact Gram matrix determinant positivity det(A A^T) = M_{12}(A)^2 + M_{13}(A)^2 + M_{23}(A)^2 ≥ 0,
  - Exact transpose symmetry det(A B^T) = det(B A^T)!
-/

namespace D4DiscreteDiscreteDiscreteCauchyBinet2x3MatrixDeterminantBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: EXACT 2x3 Cauchy-Binet determinant identity det(A B^T) = Σ_{i<j} M_{ij}(A) M_{ij}(B)! -/
theorem cauchy_binet_2x3_exact
    (a1 a2 a3 b1 b2 b3 p1 p2 p3 q1 q2 q3 : Int) :
    let ab11 := a1 * p1 + a2 * p2 + a3 * p3
    let ab12 := a1 * q1 + a2 * q2 + a3 * q3
    let ab21 := b1 * p1 + b2 * p2 + b3 * p3
    let ab22 := b1 * q1 + b2 * q2 + b3 * q3
    ab11 * ab22 - ab12 * ab21 =
      (a1 * b2 - a2 * b1) * (p1 * q2 - p2 * q1) +
      (a1 * b3 - a3 * b1) * (p1 * q3 - p3 * q1) +
      (a2 * b3 - a3 * b2) * (p2 * q3 - p3 * q2) := by
  grind

/-- Theorem 2: Exact 2x3 Gram determinant sum-of-squares positivity det(A A^T) ≥ 0! -/
theorem cauchy_binet_2x3_gram_nonneg (a1 a2 a3 b1 b2 b3 : Int) :
    let g11 := a1 * a1 + a2 * a2 + a3 * a3
    let g12 := a1 * b1 + a2 * b2 + a3 * b3
    let g22 := b1 * b1 + b2 * b2 + b3 * b3
    0 ≤ g11 * g22 - g12 * g12 := by
  have h := cauchy_binet_2x3_exact a1 a2 a3 b1 b2 b3 a1 a2 a3 b1 b2 b3
  have hcomm : b1 * a1 + b2 * a2 + b3 * a3 = a1 * b1 + a2 * b2 + a3 * b3 := by grind
  rw [hcomm] at h
  have s1 := sq_nonneg (a1 * b2 - a2 * b1)
  have s2 := sq_nonneg (a1 * b3 - a3 * b1)
  have s3 := sq_nonneg (a2 * b3 - a3 * b2)
  omega

/-- Theorem 3: Exact symmetry det(A B^T) = det(B A^T) for ALL 2x3 integer matrices! -/
theorem cauchy_binet_2x3_symmetric (a1 a2 a3 b1 b2 b3 p1 p2 p3 q1 q2 q3 : Int) :
    (a1 * p1 + a2 * p2 + a3 * p3) * (b1 * q1 + b2 * q2 + b3 * q3) -
    (a1 * q1 + a2 * q2 + a3 * q3) * (b1 * p1 + b2 * p2 + b3 * p3) =
    (p1 * a1 + p2 * a2 + p3 * a3) * (q1 * b1 + q2 * b2 + q3 * b3) -
    (p1 * b1 + p2 * b2 + p3 * b3) * (q1 * a1 + q2 * a2 + q3 * a3) := by
  grind

end D4DiscreteDiscreteDiscreteCauchyBinet2x3MatrixDeterminantBridge
