/-
  D4DiscreteDiscreteDiscreteMatrix2x2CommutatorScalarSquareBridge.lean
  Constructive Flagship Bridge #603 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 8-Variable 2x2 Matrix Commutator Algebra (sl(2) / su(2) Gauge Curvature [A_μ, A_ν]):
  For ANY two 2x2 integer matrices A, B ∈ M_2(Z), let C = [A, B] = A B - B A:
  - Universal tracelessness: Tr([A, B]) = 0!
  - Universal scalar-square theorem: [A, B]^2 = -det([A, B]) * I_2 (all 4 entries universally!)!
  - Universal double-commutator scalar projection: [[A, B]^2, X] = 0 for EVERY X ∈ M_2(Z) (central Casimir)!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2CommutatorScalarSquareBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mTr (X : M2) : Int := X.a + X.d
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mSub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def mComm (X Y : M2) : M2 := mSub (mMul X Y) (mMul Y X)
def mScalar (s : Int) : M2 := ⟨s, 0, 0, s⟩

/-- Theorem 1: Universal 2x2 commutator tracelessness Tr([A, B]) = 0 ∀ A, B ∈ M_2(Z)! -/
theorem mat2_commutator_traceless (A B : M2) :
    mTr (mComm A B) = 0 := by
  cases A; cases B; simp only [mTr, mComm, mSub, mMul]; grind

/-- Theorem 2: Universal 2x2 commutator scalar-square identity [A, B]^2 = -det([A, B]) * I_2! -/
theorem mat2_commutator_square_is_scalar (A B : M2) :
    mMul (mComm A B) (mComm A B) = mScalar (-mDet (mComm A B)) := by
  have ht : mTr (mComm A B) = 0 := mat2_commutator_traceless A B
  generalize mComm A B = C at ht ⊢
  cases C; simp only [mTr, mMul, mScalar, mDet] at ht ⊢
  congr 1 <;> grind

/-- Theorem 3: Universal centrality [[A, B]^2, X] = 0 (2x2 curvature Casimir commutes with ALL X ∈ M_2(Z))! -/
theorem mat2_commutator_square_central (A B X : M2) :
    mComm (mMul (mComm A B) (mComm A B)) X = ⟨0, 0, 0, 0⟩ := by
  rw [mat2_commutator_square_is_scalar A B]
  generalize -mDet (mComm A B) = s
  cases X; simp only [mComm, mSub, mMul, mScalar]; congr 1 <;> grind

end D4DiscreteDiscreteDiscreteMatrix2x2CommutatorScalarSquareBridge
