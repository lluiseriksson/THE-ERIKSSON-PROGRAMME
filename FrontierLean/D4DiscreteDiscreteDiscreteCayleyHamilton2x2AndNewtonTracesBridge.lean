/-
  D4DiscreteDiscreteDiscreteCayleyHamilton2x2AndNewtonTracesBridge.lean
  Constructive Flagship Bridge #436 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Cayley-Hamilton Theorem & Newton Power-Trace Tower over Z (SU(2) / Transfer Matrices):
  For EVERY 2x2 matrix A ∈ M_2(Z) with trace t = Tr(A) and determinant d = det(A):
  - Exact Cayley-Hamilton matrix identity: A^2 - t A + d I_2 = 0,
  - Exact Newton power-trace recurrence:
      Tr(A^2) = t^2 - 2 d,
      Tr(A^3) = t^3 - 3 t d,
      Tr(A^4) = t^4 - 4 t^2 d + 2 d^2!
-/

namespace D4DiscreteDiscreteDiscreteCayleyHamilton2x2AndNewtonTracesBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mAdd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def mSub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def mScale (k : Int) (X : M2) : M2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
def mMul (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def mId : M2 := ⟨1, 0, 0, 1⟩
def mZero : M2 := ⟨0, 0, 0, 0⟩
def mTr (X : M2) : Int := X.a + X.d
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal 2x2 Cayley-Hamilton Theorem A^2 - Tr(A) A + det(A) I_2 = 0 ∀ A ∈ M_2(Z)! -/
theorem cayley_hamilton_2x2_universal (A : M2) :
    mAdd (mSub (mMul A A) (mScale (mTr A) A)) (mScale (mDet A) mId) = mZero := by
  cases A; simp only [mAdd, mSub, mMul, mScale, mTr, mDet, mId, mZero]; grind

/-- Theorem 2: Exact Newton power-trace identities Tr(A^2) = t^2 - 2d and Tr(A^3) = t^3 - 3 t d ∀ A ∈ M_2(Z)! -/
theorem newton_power_traces_2_and_3 (A : M2) :
    mTr (mMul A A) = mTr A * mTr A - 2 * mDet A ∧
    mTr (mMul (mMul A A) A) = mTr A * mTr A * mTr A - 3 * mTr A * mDet A := by
  cases A; simp only [mTr, mMul, mDet]; grind

/-- Theorem 3: Exact 4th Newton power-trace identity Tr(A^4) = t^4 - 4 t^2 d + 2 d^2 ∀ A ∈ M_2(Z)! -/
theorem newton_power_trace_4 (A : M2) :
    let A2 := mMul A A
    mTr (mMul A2 A2) =
      mTr A * mTr A * mTr A * mTr A - 4 * (mTr A * mTr A) * mDet A + 2 * (mDet A * mDet A) := by
  have h2 := (newton_power_traces_2_and_3 A).1
  have hdet2 : mDet (mMul A A) = mDet A * mDet A := by cases A; simp only [mDet, mMul]; grind
  have h4 := (newton_power_traces_2_and_3 (mMul A A)).1
  rw [h2, hdet2] at h4
  grind

end D4DiscreteDiscreteDiscreteCayleyHamilton2x2AndNewtonTracesBridge
