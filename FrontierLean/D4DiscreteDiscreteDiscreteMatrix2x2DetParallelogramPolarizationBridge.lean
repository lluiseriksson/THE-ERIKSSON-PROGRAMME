/-
  D4DiscreteDiscreteDiscreteMatrix2x2DetParallelogramPolarizationBridge.lean
  Constructive Flagship Bridge #612 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 8-Variable 2x2 Matrix Determinant Parallelogram & Adjugate-Trace Polarization Laws:
  For ANY two 2x2 integer matrices A, B ∈ M_2(Z):
  - Exact determinant parallelogram law: det(A + B) + det(A - B) = 2 * det(A) + 2 * det(B)!
  - Exact determinant polarization:      det(A + B) = det(A) + det(B) + Tr(A * adj(B))!
  - Exact characteristic shift identity: det(A + s I_2) = det(A) + s * Tr(A) + s^2  ∀ s ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2DetParallelogramPolarizationBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mTr (X : M2) : Int := X.a + X.d
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mAdj (X : M2) : M2 := ⟨X.d, -X.b, -X.c, X.a⟩
def mAdd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def mSub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Theorem 1: Universal 2x2 determinant parallelogram law det(A + B) + det(A - B) = 2 det(A) + 2 det(B)! -/
theorem mat2_det_parallelogram_law (A B : M2) :
    mDet (mAdd A B) + mDet (mSub A B) = 2 * mDet A + 2 * mDet B := by
  cases A; cases B; simp only [mDet, mAdd, mSub]; grind

/-- Theorem 2: Universal 2x2 determinant adjugate-trace polarization det(A+B) = det(A) + det(B) + Tr(A adj(B))! -/
theorem mat2_det_adjugate_polarization (A B : M2) :
    mDet (mAdd A B) = mDet A + mDet B + mTr (mMul A (mAdj B)) := by
  cases A; cases B; simp only [mDet, mAdd, mTr, mMul, mAdj]; grind

/-- Theorem 3: Universal characteristic shift det(A + s I_2) = det(A) + s Tr(A) + s^2 ∀ A ∈ M_2(Z), ∀ s ∈ Z! -/
theorem mat2_det_scalar_shift_charpoly (A : M2) (s : Int) :
    mDet (mAdd A ⟨s, 0, 0, s⟩) = mDet A + s * mTr A + s * s := by
  cases A; simp only [mDet, mAdd, mTr]; grind

end D4DiscreteDiscreteDiscreteMatrix2x2DetParallelogramPolarizationBridge
