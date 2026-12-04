/-
  D4DiscreteDiscrete4DMatrix3x3Sl3CommutatorTracelessAndSkewBridge.lean
  Constructive Flagship Bridge #805 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 18-Variable 3x3 Matrix Lie Algebra sl_3(Z) Commutator Foundations (SU(3) QCD Gluon Algebra):
  For ANY A, B ∈ M_3(Z) (18 integer variables):
  - Universal sl_3 closure: tr([A, B]) = 0!
  - Universal skew-symmetry: [A, B] + [B, A] = 0 across ALL 9 entries!
  - Universal transpose-commutator sign flip: [A, B]^T = -[A^T, B^T] = [B^T, A^T] across ALL 9 entries!
-/

namespace D4DiscreteDiscrete4DMatrix3x3Sl3CommutatorTracelessAndSkewBridge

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

def madd (X Y : M3) : M3 :=
  ⟨X.a11+Y.a11, X.a12+Y.a12, X.a13+Y.a13, X.a21+Y.a21, X.a22+Y.a22, X.a23+Y.a23, X.a31+Y.a31, X.a32+Y.a32, X.a33+Y.a33⟩
def msub (X Y : M3) : M3 :=
  ⟨X.a11-Y.a11, X.a12-Y.a12, X.a13-Y.a13, X.a21-Y.a21, X.a22-Y.a22, X.a23-Y.a23, X.a31-Y.a31, X.a32-Y.a32, X.a33-Y.a33⟩
def mzero : M3 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def mmul (X Y : M3) : M3 :=
  ⟨X.a11*Y.a11 + X.a12*Y.a21 + X.a13*Y.a31, X.a11*Y.a12 + X.a12*Y.a22 + X.a13*Y.a32, X.a11*Y.a13 + X.a12*Y.a23 + X.a13*Y.a33,
   X.a21*Y.a11 + X.a22*Y.a21 + X.a23*Y.a31, X.a21*Y.a12 + X.a22*Y.a22 + X.a23*Y.a32, X.a21*Y.a13 + X.a22*Y.a23 + X.a23*Y.a33,
   X.a31*Y.a11 + X.a32*Y.a21 + X.a33*Y.a31, X.a31*Y.a12 + X.a32*Y.a22 + X.a33*Y.a32, X.a31*Y.a13 + X.a32*Y.a23 + X.a33*Y.a33⟩
def mcomm (X Y : M3) : M3 := msub (mmul X Y) (mmul Y X)
def mtrans (X : M3) : M3 := ⟨X.a11, X.a21, X.a31, X.a12, X.a22, X.a32, X.a13, X.a23, X.a33⟩
def mtr (X : M3) : Int := X.a11 + X.a22 + X.a33

/-- Theorem 1: Universal 18-variable sl_3 closure tr([A, B]) = 0! -/
theorem gl3_commutator_traceless_all_18 (X Y : M3) :
    mtr (mcomm X Y) = 0 := by
  cases X with | mk x11 x12 x13 x21 x22 x23 x31 x32 x33 =>
  cases Y with | mk y11 y12 y13 y21 y22 y23 y31 y32 y33 =>
    simp only [mtr, mcomm, msub, mmul]; grind

/-- Theorem 2: Universal 18-variable skew-symmetry [A, B] + [B, A] = 0 across all 9 entries! -/
theorem gl3_commutator_skew_symmetric_all_18 (X Y : M3) :
    madd (mcomm X Y) (mcomm Y X) = mzero := by
  cases X with | mk x11 x12 x13 x21 x22 x23 x31 x32 x33 =>
  cases Y with | mk y11 y12 y13 y21 y22 y23 y31 y32 y33 =>
    simp only [madd, mcomm, msub, mmul, mzero]; congr 1 <;> grind

/-- Theorem 3: Universal 18-variable transpose-commutator reversal [A, B]^T = [B^T, A^T] across all 9 entries! -/
theorem gl3_commutator_transpose_reversal_all_18 (X Y : M3) :
    mtrans (mcomm X Y) = mcomm (mtrans Y) (mtrans X) := by
  cases X with | mk x11 x12 x13 x21 x22 x23 x31 x32 x33 =>
  cases Y with | mk y11 y12 y13 y21 y22 y23 y31 y32 y33 =>
    simp only [mtrans, mcomm, msub, mmul]; congr 1 <;> grind

end D4DiscreteDiscrete4DMatrix3x3Sl3CommutatorTracelessAndSkewBridge
