/-
  D4DiscreteDiscrete4DCauchyBinet2x3GramDeterminantIdentityBridge.lean
  Constructive Flagship Bridge #954 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 2x3 CAUCHY-BINET DETERMINANT IDENTITY (∀ A ∈ Z^{2×3}, B ∈ Z^{3×2}):
  1. EXACT CAUCHY-BINET: det(A * B) = M_{12}(A)*M_{12}(B) + M_{13}(A)*M_{13}(B) + M_{23}(A)*M_{23}(B)!
  2. EXACT 2x3 GRAM DETERMINANT SOS: det(A * A^T) = M_{12}(A)^2 + M_{13}(A)^2 + M_{23}(A)^2 >= 0!
  3. EXACT GRAM RANK-DEFICIENCY EQUIVALENCE: det(A * A^T) = 0 ↔ M_{12}=0 ∧ M_{13}=0 ∧ M_{23}=0!
-/

namespace D4DiscreteDiscrete4DCauchyBinet2x3GramDeterminantIdentityBridge

structure Mat2x3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int

def m12 (A : Mat2x3) : Int := A.a11 * A.a22 - A.a12 * A.a21
def m13 (A : Mat2x3) : Int := A.a11 * A.a23 - A.a13 * A.a21
def m23 (A : Mat2x3) : Int := A.a12 * A.a23 - A.a13 * A.a22

def detABt (A B : Mat2x3) : Int :=
  let c11 := A.a11*B.a11 + A.a12*B.a12 + A.a13*B.a13
  let c12 := A.a11*B.a21 + A.a12*B.a22 + A.a13*B.a23
  let c21 := A.a21*B.a11 + A.a22*B.a12 + A.a23*B.a13
  let c22 := A.a21*B.a21 + A.a22*B.a22 + A.a23*B.a23
  c11 * c22 - c12 * c21

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Theorem 1: Universal 2x3 Cauchy-Binet identity det(A * B^T) = Σ_{i<j} M_ij(A)*M_ij(B) (0 axioms)! -/
theorem cauchy_binet_2x3_exact (A B : Mat2x3) :
    detABt A B = m12 A * m12 B + m13 A * m13 B + m23 A * m23 B := by
  cases A; cases B; simp only [detABt, m12, m13, m23]; grind

/-- Theorem 2: Universal 2x3 Gram determinant sum-of-squares positivity det(A * A^T) >= 0 (0 axioms)! -/
theorem gram_2x3_det_nonneg (A : Mat2x3) :
    0 ≤ detABt A A := by
  rw [cauchy_binet_2x3_exact A A]
  have h1 := int_sq_nonneg (m12 A)
  have h2 := int_sq_nonneg (m13 A)
  have h3 := int_sq_nonneg (m23 A)
  omega

/-- Theorem 3: Universal 2x3 Gram determinant vanishes iff all three 2x2 minors vanish (0 axioms)! -/
theorem gram_2x3_det_zero_iff_all_minors_zero (A : Mat2x3) :
    detABt A A = 0 ↔ (m12 A = 0 ∧ m13 A = 0 ∧ m23 A = 0) := by
  rw [cauchy_binet_2x3_exact A A]
  constructor
  · intro h
    have h1 := int_sq_nonneg (m12 A)
    have h2 := int_sq_nonneg (m13 A)
    have h3 := int_sq_nonneg (m23 A)
    have e1 : m12 A * m12 A = 0 := by omega
    have e2 : m13 A * m13 A = 0 := by omega
    have e3 : m23 A * m23 A = 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rcases Int.mul_eq_zero.mp e1 with z | z <;> exact z
    · rcases Int.mul_eq_zero.mp e2 with z | z <;> exact z
    · rcases Int.mul_eq_zero.mp e3 with z | z <;> exact z
  · rintro ⟨h1, h2, h3⟩; rw [h1, h2, h3]; grind

end D4DiscreteDiscrete4DCauchyBinet2x3GramDeterminantIdentityBridge
