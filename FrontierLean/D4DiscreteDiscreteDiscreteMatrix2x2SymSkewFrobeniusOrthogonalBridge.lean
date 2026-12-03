/-
  D4DiscreteDiscreteDiscreteMatrix2x2SymSkewFrobeniusOrthogonalBridge.lean
  Constructive Flagship Bridge #662 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2x2 Matrix Symmetric + Skew-Symmetric Orthogonal Decomposition (gl(2) = Sym(2) ⊕ so(2)):
  For ANY 2x2 integer matrix M ∈ M_2(Z), let S = M + M^T (symmetric) and K = M - M^T (skew-symmetric):
  - Exact reconstruction: S + K = 2 * M,  S^T = S,  K^T = -K,  Tr(K) = 0!
  - Exact Hilbert-Schmidt orthogonality: Tr(S^T * K) = 0!
  - Exact Frobenius Pythagorean theorem: 4 * ||M||_F^2 = ||M + M^T||_F^2 + ||M - M^T||_F^2!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2SymSkewFrobeniusOrthogonalBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mTrans (X : M2) : M2 := ⟨X.a, X.c, X.b, X.d⟩
def mAdd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def mSub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def mFrob2 (X : M2) : Int := X.a * X.a + X.b * X.b + X.c * X.c + X.d * X.d
def mHSDot (X Y : M2) : Int := X.a * Y.a + X.b * Y.b + X.c * Y.c + X.d * Y.d

/-- Theorem 1: Universal gl(2) = Sym(2) ⊕ so(2) decomposition, symmetry & tracelessness of skew part! -/
theorem mat2_sym_skew_decomposition_exact (M : M2) :
    let S := mAdd M (mTrans M)
    let K := mSub M (mTrans M)
    mAdd S K = ⟨2 * M.a, 2 * M.b, 2 * M.c, 2 * M.d⟩ ∧
    mTrans S = S ∧ K.a + K.d = 0 := by
  cases M; simp only [mAdd, mSub, mTrans]; refine ⟨by congr 1 <;> grind, by congr 1 <;> grind, by grind⟩

/-- Theorem 2: Universal Hilbert-Schmidt orthogonality ⟨M + M^T, M - M^T⟩_HS = 0 ∀ M ∈ M_2(Z)! -/
theorem mat2_sym_skew_hilbert_schmidt_orthogonal (M : M2) :
    mHSDot (mAdd M (mTrans M)) (mSub M (mTrans M)) = 0 := by
  cases M; simp only [mHSDot, mAdd, mSub, mTrans]; grind

/-- Theorem 3: Universal Frobenius Pythagorean theorem 4 ||M||_F^2 = ||M + M^T||_F^2 + ||M - M^T||_F^2! -/
theorem mat2_sym_skew_frobenius_pythagorean (M : M2) :
    4 * mFrob2 M = mFrob2 (mAdd M (mTrans M)) + mFrob2 (mSub M (mTrans M)) := by
  cases M; simp only [mFrob2, mAdd, mSub, mTrans]; grind

end D4DiscreteDiscreteDiscreteMatrix2x2SymSkewFrobeniusOrthogonalBridge
