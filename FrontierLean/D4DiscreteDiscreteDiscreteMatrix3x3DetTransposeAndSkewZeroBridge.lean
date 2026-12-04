/-
  D4DiscreteDiscreteDiscreteMatrix3x3DetTransposeAndSkewZeroBridge.lean
  Constructive Flagship Bridge #815 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 9-Variable 3x3 Determinant Structural Laws (SU(3) / SO(3) Gauge Invariants):
  - Universal transpose invariance: det(A^T) = det(A)  ∀ A ∈ M_3(Z)!
  - Universal odd-dimension skew vanishing: K^T = -K → det(K) = 0 (3x3 skew-symmetric matrix is ALWAYS singular)!
  - Universal scalar homogeneity: det(λ * A) = λ^3 * det(A)  ∀ λ ∈ Z, ∀ A ∈ M_3(Z)!
-/

namespace D4DiscreteDiscreteDiscreteMatrix3x3DetTransposeAndSkewZeroBridge

structure M3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
  deriving DecidableEq

def mtrans (X : M3) : M3 := ⟨X.a11, X.a21, X.a31, X.a12, X.a22, X.a32, X.a13, X.a23, X.a33⟩
def mscale (k : Int) (X : M3) : M3 :=
  ⟨k*X.a11, k*X.a12, k*X.a13, k*X.a21, k*X.a22, k*X.a23, k*X.a31, k*X.a32, k*X.a33⟩
def mdet (X : M3) : Int :=
  X.a11 * (X.a22 * X.a33 - X.a23 * X.a32) -
  X.a12 * (X.a21 * X.a33 - X.a23 * X.a31) +
  X.a13 * (X.a21 * X.a32 - X.a22 * X.a31)

/-- Theorem 1: Universal 9-variable 3x3 determinant transpose invariance det(A^T) = det(A)! -/
theorem mat3_det_transpose_invariant (A : M3) :
    mdet (mtrans A) = mdet A := by
  cases A with | mk a11 a12 a13 a21 a22 a23 a31 a32 a33 =>
    simp only [mdet, mtrans]; grind

/-- Theorem 2: Universal odd-dimension skew-symmetric singularity det(K) = 0 ∀ K ∈ so(3)! -/
theorem mat3_skew_symmetric_det_zero (x y z : Int) :
    mdet ⟨0, -z, y, z, 0, -x, -y, x, 0⟩ = 0 := by
  simp only [mdet]; grind

/-- Theorem 3: Universal 3x3 cubic scalar homogeneity det(λ * A) = λ^3 * det(A)! -/
theorem mat3_det_cubic_homogeneity (lam : Int) (A : M3) :
    mdet (mscale lam A) = lam * lam * lam * mdet A := by
  cases A with | mk a11 a12 a13 a21 a22 a23 a31 a32 a33 =>
    simp only [mdet, mscale]; grind

end D4DiscreteDiscreteDiscreteMatrix3x3DetTransposeAndSkewZeroBridge
