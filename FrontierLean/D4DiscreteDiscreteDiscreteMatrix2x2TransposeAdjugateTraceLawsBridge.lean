/-
  D4DiscreteDiscreteDiscreteMatrix2x2TransposeAdjugateTraceLawsBridge.lean
  Constructive Flagship Bridge #703 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2x2 Integer Matrix Algebra (8-Variable Complete Identities):
  - Transpose anti-automorphism: (A * B)^T = B^T * A^T  ∀ A, B ∈ M_2(Z)!
  - Adjugate anti-automorphism & determinant: adj(A * B) = adj(B) * adj(A) and A * adj(A) = (det A) I_2!
  - Trace cyclicity & Cayley-Hamilton trace-square: tr(AB) = tr(BA) and tr(A^2) = tr(A)^2 - 2 det(A)!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2TransposeAdjugateTraceLawsBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mmul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def mtrans (X : M2) : M2 := ⟨X.a, X.c, X.b, X.d⟩
def madj (X : M2) : M2 := ⟨X.d, -X.b, -X.c, X.a⟩
def mtr (X : M2) : Int := X.a + X.d
def mdet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal transpose anti-automorphism (A * B)^T = B^T * A^T ∀ A, B ∈ M_2(Z)! -/
theorem mat2_transpose_anti_automorphism (X Y : M2) :
    mtrans (mmul X Y) = mmul (mtrans Y) (mtrans X) := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [mtrans, mmul]; congr 1 <;> grind

/-- Theorem 2: Universal adjugate anti-automorphism adj(AB) = adj(B) adj(A) & A * adj(A) = (det A) I_2! -/
theorem mat2_adjugate_anti_automorphism_and_inverse (X Y : M2) :
    madj (mmul X Y) = mmul (madj Y) (madj X) ∧
    mmul X (madj X) = ⟨mdet X, 0, 0, mdet X⟩ := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [madj, mmul, mdet]
    constructor <;> (congr 1 <;> grind)

/-- Theorem 3: Universal trace cyclicity tr(AB) = tr(BA) & Newton-Girard tr(A^2) = tr(A)^2 - 2 det(A)! -/
theorem mat2_trace_cyclicity_and_newton_girard (X Y : M2) :
    mtr (mmul X Y) = mtr (mmul Y X) ∧
    mtr (mmul X X) = mtr X * mtr X - 2 * mdet X := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [mtr, mmul, mdet]; constructor <;> grind

end D4DiscreteDiscreteDiscreteMatrix2x2TransposeAdjugateTraceLawsBridge
