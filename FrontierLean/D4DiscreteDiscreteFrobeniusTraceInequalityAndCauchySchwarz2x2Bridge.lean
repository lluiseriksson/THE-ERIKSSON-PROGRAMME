/-
  D4DiscreteDiscreteFrobeniusTraceInequalityAndCauchySchwarz2x2Bridge.lean
  Constructive Flagship Bridge #338 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Matrix Frobenius Norm Submultiplicativity & Hilbert-Schmidt Cauchy-Schwarz:
  - Exact algebraic sum-of-squares submultiplicativity defect:
    ‖A‖_F^2 ‖B‖_F^2 - ‖A B‖_F^2 =
      (a11 b21 - a12 b11)^2 + (a11 b22 - a12 b12)^2 + (a21 b21 - a22 b11)^2 + (a21 b22 - a22 b12)^2 ≥ 0!
  - Exact Hilbert-Schmidt inner-product Cauchy-Schwarz Tr(A^T B)^2 ≤ ‖A‖_F^2 ‖B‖_F^2,
  - Exact Frobenius norm transpose invariance ‖A^T‖_F^2 = ‖A‖_F^2 ≥ 0!
-/

namespace D4DiscreteDiscreteFrobeniusTraceInequalityAndCauchySchwarz2x2Bridge

def frobSq (a b c d : Int) : Int := a * a + b * b + c * c + d * d

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: EXACT 2x2 Frobenius norm submultiplicativity ‖A B‖_F^2 ≤ ‖A‖_F^2 ‖B‖_F^2
    with explicit 4-square algebraic remainder for ALL A, B ∈ M_2(Z)! -/
theorem mat2_frobenius_submultiplicative (a11 a12 a21 a22 b11 b12 b21 b22 : Int) :
    frobSq a11 a12 a21 a22 * frobSq b11 b12 b21 b22 -
      frobSq (a11 * b11 + a12 * b21) (a11 * b12 + a12 * b22)
             (a21 * b11 + a22 * b21) (a21 * b12 + a22 * b22) =
      (a11 * b21 - a12 * b11) * (a11 * b21 - a12 * b11) +
      (a11 * b22 - a12 * b12) * (a11 * b22 - a12 * b12) +
      (a21 * b21 - a22 * b11) * (a21 * b21 - a22 * b11) +
      (a21 * b22 - a22 * b12) * (a21 * b22 - a22 * b12) ∧
    frobSq (a11 * b11 + a12 * b21) (a11 * b12 + a12 * b22)
           (a21 * b11 + a22 * b21) (a21 * b12 + a22 * b22) ≤
      frobSq a11 a12 a21 a22 * frobSq b11 b12 b21 b22 := by
  have heq : frobSq a11 a12 a21 a22 * frobSq b11 b12 b21 b22 -
      frobSq (a11 * b11 + a12 * b21) (a11 * b12 + a12 * b22)
             (a21 * b11 + a22 * b21) (a21 * b12 + a22 * b22) =
      (a11 * b21 - a12 * b11) * (a11 * b21 - a12 * b11) +
      (a11 * b22 - a12 * b12) * (a11 * b22 - a12 * b12) +
      (a21 * b21 - a22 * b11) * (a21 * b21 - a22 * b11) +
      (a21 * b22 - a22 * b12) * (a21 * b22 - a22 * b12) := by
    simp only [frobSq]; grind
  have s1 := sq_nonneg (a11 * b21 - a12 * b11)
  have s2 := sq_nonneg (a11 * b22 - a12 * b12)
  have s3 := sq_nonneg (a21 * b21 - a22 * b11)
  have s4 := sq_nonneg (a21 * b22 - a22 * b12)
  omega

/-- Theorem 2: Exact 2x2 Hilbert-Schmidt Cauchy-Schwarz Tr(A^T B)^2 ≤ ‖A‖_F^2 ‖B‖_F^2! -/
theorem mat2_hilbert_schmidt_cauchy_schwarz (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ≤
    frobSq a1 a2 a3 a4 * frobSq b1 b2 b3 b4 := by
  have heq : frobSq a1 a2 a3 a4 * frobSq b1 b2 b3 b4 -
      (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) =
      (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) + (a1 * b3 - a3 * b1) * (a1 * b3 - a3 * b1) +
      (a1 * b4 - a4 * b1) * (a1 * b4 - a4 * b1) + (a2 * b3 - a3 * b2) * (a2 * b3 - a3 * b2) +
      (a2 * b4 - a4 * b2) * (a2 * b4 - a4 * b2) + (a3 * b4 - a4 * b3) * (a3 * b4 - a4 * b3) := by
    simp only [frobSq]; grind
  have s1 := sq_nonneg (a1 * b2 - a2 * b1); have s2 := sq_nonneg (a1 * b3 - a3 * b1)
  have s3 := sq_nonneg (a1 * b4 - a4 * b1); have s4 := sq_nonneg (a2 * b3 - a3 * b2)
  have s5 := sq_nonneg (a2 * b4 - a4 * b2); have s6 := sq_nonneg (a3 * b4 - a4 * b3)
  omega

/-- Theorem 3: Exact Frobenius norm transpose invariance & non-negativity! -/
theorem mat2_frobenius_transpose_invariant (a b c d : Int) :
    frobSq a c b d = frobSq a b c d ∧ 0 ≤ frobSq a b c d := by
  have s1 := sq_nonneg a; have s2 := sq_nonneg b; have s3 := sq_nonneg c; have s4 := sq_nonneg d
  simp only [frobSq]
  omega

end D4DiscreteDiscreteFrobeniusTraceInequalityAndCauchySchwarz2x2Bridge
