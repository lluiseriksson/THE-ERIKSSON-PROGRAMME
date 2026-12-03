/-
  D4DiscreteDiscreteDiscreteCauchyBinet2x3GramDetIdentityBridge.lean
  Constructive Flagship Bridge #608 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 6-Variable Cauchy-Binet Formula for 2x3 Integer Matrices (2-Form / Plaquette Area Norm):
  For ANY 2x3 matrix A = [[u1, u2, u3], [v1, v2, v3]] ∈ M_{2x3}(Z):
  - Exact Cauchy-Binet Gram determinant identity:
      det(A * A^T) = ||u||^2 * ||v||^2 - ⟨u, v⟩^2
                   = (u1 v2 - u2 v1)^2 + (u1 v3 - u3 v1)^2 + (u2 v3 - u3 v2)^2 ≥ 0!
  - Exact 2x3 rectangular Cauchy-Binet product formula for ANY A ∈ M_{2x3}(Z), B ∈ M_{3x2}(Z):
      det(A * B) = M_{12}(A) M_{12}(B) + M_{13}(A) M_{13}(B) + M_{23}(A) M_{23}(B)!
-/

namespace D4DiscreteDiscreteDiscreteCauchyBinet2x3GramDetIdentityBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x); grind

/-- Theorem 1: Universal 12-variable 2x3 × 3x2 Cauchy-Binet determinant formula det(A B) = Σ M_I(A) M_I(B)! -/
theorem cauchy_binet_2x3_rectangular_det_identity
    (a1 a2 a3 b1 b2 b3 c1 c2 c3 d1 d2 d3 : Int) :
    let p11 := a1 * c1 + a2 * c2 + a3 * c3
    let p12 := a1 * d1 + a2 * d2 + a3 * d3
    let p21 := b1 * c1 + b2 * c2 + b3 * c3
    let p22 := b1 * d1 + b2 * d2 + b3 * d3
    p11 * p22 - p12 * p21 =
      (a1 * b2 - a2 * b1) * (c1 * d2 - c2 * d1) +
      (a1 * b3 - a3 * b1) * (c1 * d3 - c3 * d1) +
      (a2 * b3 - a3 * b2) * (c2 * d3 - c3 * d2) := by
  grind

/-- Theorem 2: Universal Gram determinant det(A A^T) = sum of squared 2x2 minors ≥ 0! -/
theorem cauchy_binet_2x3_gram_det_nonneg (a1 a2 a3 b1 b2 b3 : Int) :
    let g11 := a1 * a1 + a2 * a2 + a3 * a3
    let g12 := a1 * b1 + a2 * b2 + a3 * b3
    let g22 := b1 * b1 + b2 * b2 + b3 * b3
    0 ≤ g11 * g22 - g12 * g12 := by
  have hid := cauchy_binet_2x3_rectangular_det_identity a1 a2 a3 b1 b2 b3 a1 a2 a3 b1 b2 b3
  have hcomm : (a1 * b1 + a2 * b2 + a3 * b3) * (b1 * a1 + b2 * a2 + b3 * a3) =
      (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) := by grind
  have s1 := sq_nonneg (a1 * b2 - a2 * b1)
  have s2 := sq_nonneg (a1 * b3 - a3 * b1)
  have s3 := sq_nonneg (a2 * b3 - a3 * b2)
  omega

/-- Theorem 3: Universal 3D Cauchy-Schwarz inequality ⟨u, v⟩^2 ≤ ||u||^2 ||v||^2 as Cauchy-Binet corollary! -/
theorem cauchy_schwarz_3d_from_cauchy_binet (a1 a2 a3 b1 b2 b3 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3) * (a1 * b1 + a2 * b2 + a3 * b3) ≤
    (a1 * a1 + a2 * a2 + a3 * a3) * (b1 * b1 + b2 * b2 + b3 * b3) := by
  have h := cauchy_binet_2x3_gram_det_nonneg a1 a2 a3 b1 b2 b3
  omega

end D4DiscreteDiscreteDiscreteCauchyBinet2x3GramDetIdentityBridge
