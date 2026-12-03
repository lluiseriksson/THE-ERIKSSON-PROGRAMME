/-
  D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonPowerTraceAllNBridge.lean
  Constructive Flagship Bridge #546 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2x2 Integer Matrix Cayley-Hamilton & All-n Power-Trace Recurrence (SU(2) Wilson Loops):
  For ANY 2x2 matrix A ∈ M_2(Z) and ANY power n ∈ N:
  - Exact Cayley-Hamilton: A^2 = Tr(A) * A - det(A) * I_2 (all 4 entries universally!),
  - Universal matrix power recurrence: A^{n+2} = Tr(A) * A^{n+1} - det(A) * A^n ∀ n ∈ N,
  - Universal Wilson-loop power-trace Newton law: Tr(A^{n+2}) = Tr(A) * Tr(A^{n+1}) - det(A) * Tr(A^n) ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonPowerTraceAllNBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mId : M2 := ⟨1, 0, 0, 1⟩
def mTr (X : M2) : Int := X.a + X.d
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c

def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def mScale (s : Int) (X : M2) : M2 := ⟨s * X.a, s * X.b, s * X.c, s * X.d⟩
def mSub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩

def mPow (A : M2) : Nat → M2
  | 0 => mId
  | n + 1 => mMul (mPow A n) A

/-- Theorem 1: Universal 2x2 Cayley-Hamilton identity A^2 = Tr(A) A - det(A) I_2 ∀ A ∈ M_2(Z)! -/
theorem mat2_cayley_hamilton_exact (A : M2) :
    mMul A A = mSub (mScale (mTr A) A) (mScale (mDet A) mId) := by
  cases A; simp only [mMul, mSub, mScale, mTr, mDet, mId]; congr 1 <;> grind

/-- Theorem 2: Universal all-n matrix power recurrence A^{n+2} = Tr(A) A^{n+1} - det(A) A^n! -/
theorem mat2_power_cayley_hamilton_recurrence_all_n (A : M2) (n : Nat) :
    mPow A (n + 2) = mSub (mScale (mTr A) (mPow A (n + 1))) (mScale (mDet A) (mPow A n)) := by
  have h1 : mPow A (n + 2) = mMul (mMul (mPow A n) A) A := rfl
  have h2 : mPow A (n + 1) = mMul (mPow A n) A := rfl
  rw [h1, h2]
  generalize mPow A n = P
  cases P; cases A
  simp only [mMul, mSub, mScale, mTr, mDet]
  congr 1 <;> grind

/-- Theorem 3: Universal Wilson-loop power-trace Newton law Tr(A^{n+2}) = Tr(A) Tr(A^{n+1}) - det(A) Tr(A^n)! -/
theorem mat2_power_trace_newton_law_all_n (A : M2) (n : Nat) :
    mTr (mPow A (n + 2)) = mTr A * mTr (mPow A (n + 1)) - mDet A * mTr (mPow A n) := by
  rw [mat2_power_cayley_hamilton_recurrence_all_n A n]
  simp only [mTr, mSub, mScale]; grind

end D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonPowerTraceAllNBridge
