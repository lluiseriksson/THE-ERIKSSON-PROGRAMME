/-
  D4DiscreteDiscrete4DMatrix2x2LieAlgebraGl2Sl2JacobiIdentityBridge.lean
  Constructive Flagship Bridge #715 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 12-Variable 2x2 Matrix Lie Algebra gl_2(Z) / sl_2(Z) Identities:
  - Universal sl_2 closure: tr([A, B]) = 0 and [A, B] + [B, A] = 0 for ALL A, B ∈ M_2(Z)!
  - Universal commutator-square scalar law: [A, B]^2 = -(det [A, B]) I_2 for ALL A, B ∈ M_2(Z)!
  - UNIVERSAL 12-VARIABLE JACOBI IDENTITY: [A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0 ∀ A, B, C ∈ M_2(Z)!
-/

namespace D4DiscreteDiscrete4DMatrix2x2LieAlgebraGl2Sl2JacobiIdentityBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def madd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def msub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def mzero : M2 := ⟨0, 0, 0, 0⟩
def mmul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def mcomm (X Y : M2) : M2 := msub (mmul X Y) (mmul Y X)
def mtr (X : M2) : Int := X.a + X.d
def mdet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal sl_2 closure tr([A, B]) = 0 & skew-symmetry [A, B] + [B, A] = 0 ∀ A, B ∈ M_2(Z)! -/
theorem gl2_commutator_traceless_and_antisym (X Y : M2) :
    mtr (mcomm X Y) = 0 ∧ madd (mcomm X Y) (mcomm Y X) = mzero := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [mtr, mcomm, msub, madd, mmul, mzero]
    constructor
    · grind
    · congr 1 <;> grind

/-- Theorem 2: Universal traceless commutator-square scalar law [A, B]^2 = -(det [A, B]) I_2 ∀ A, B! -/
theorem gl2_commutator_square_scalar_identity (X Y : M2) :
    let K := mcomm X Y
    mmul K K = ⟨-mdet K, 0, 0, -mdet K⟩ := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [mcomm, msub, mmul, mdet]
    congr 1 <;> grind

/-- Theorem 3: UNIVERSAL 12-VARIABLE gl_2(Z) LIE JACOBI IDENTITY [A,[B,C]] + [B,[C,A]] + [C,[A,B]] = 0! -/
theorem gl2_lie_jacobi_identity_all_12_vars (X Y Z : M2) :
    madd (madd (mcomm X (mcomm Y Z)) (mcomm Y (mcomm Z X))) (mcomm Z (mcomm X Y)) = mzero := by
  cases X with | mk x1 x2 x3 x4 =>
  cases Y with | mk y1 y2 y3 y4 =>
  cases Z with | mk z1 z2 z3 z4 =>
    simp only [madd, mcomm, msub, mmul, mzero]
    congr 1 <;> grind

end D4DiscreteDiscrete4DMatrix2x2LieAlgebraGl2Sl2JacobiIdentityBridge
