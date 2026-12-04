/-
  D4DiscreteDiscrete4DMatrix2x2CommutatorAnticommutatorJordanSplitBridge.lean
  Constructive Flagship Bridge #795 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 8-Variable 2x2 Matrix Commutator/Anticommutator & Jordan-Lie Algebra Identities:
  For ANY A, B ∈ M_2(Z):
  - Exact Lie-Jordan split: 2 * (A * B) = [A, B] + {A, B}  (commutator + anticommutator)!
  - Universal Jordan symmetry: {A, B} = {B, A} and tr({A, B}) = 2 * tr(A * B)!
  - Universal commutator-anticommutator orthogonality: tr([A, B] * {A, B}) = 0 (since tr(A^2 B^2 - B^2 A^2) = 0)!
-/

namespace D4DiscreteDiscrete4DMatrix2x2CommutatorAnticommutatorJordanSplitBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def madd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def msub (X Y : M2) : M2 := ⟨X.a - Y.a, X.b - Y.b, X.c - Y.c, X.d - Y.d⟩
def mscale (k : Int) (X : M2) : M2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩
def mmul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def mcomm (X Y : M2) : M2 := msub (mmul X Y) (mmul Y X)
def manti (X Y : M2) : M2 := madd (mmul X Y) (mmul Y X)
def mtr (X : M2) : Int := X.a + X.d

/-- Theorem 1: Universal Lie-Jordan split 2*(A*B) = [A, B] + {A, B} & Jordan symmetry {A, B} = {B, A}! -/
theorem mat2_lie_jordan_split_and_symmetry (X Y : M2) :
    mscale 2 (mmul X Y) = madd (mcomm X Y) (manti X Y) ∧
    manti X Y = manti Y X := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [mscale, mmul, madd, mcomm, manti, msub]
    constructor <;> (congr 1 <;> grind)

/-- Theorem 2: Universal Jordan trace law tr({A, B}) = 2 * tr(A * B) & commutator-anticommutator orthogonality! -/
theorem mat2_jordan_trace_and_comm_anti_orthogonal (X Y : M2) :
    mtr (manti X Y) = 2 * mtr (mmul X Y) ∧
    mtr (mmul (mcomm X Y) (manti X Y)) = 0 := by
  cases X with | mk a b c d => cases Y with | mk e f g h =>
    simp only [mtr, manti, mcomm, mmul, madd, msub]; constructor <;> grind

/-- Theorem 3: Universal Lie derivation identity [A, B * C] = [A, B] * C + B * [A, C] (12 variables)! -/
theorem mat2_commutator_leibniz_derivation (X Y Z : M2) :
    mcomm X (mmul Y Z) = madd (mmul (mcomm X Y) Z) (mmul Y (mcomm X Z)) := by
  cases X with | mk x1 x2 x3 x4 => cases Y with | mk y1 y2 y3 y4 => cases Z with | mk z1 z2 z3 z4 =>
    simp only [mcomm, mmul, madd, msub]; congr 1 <;> grind

end D4DiscreteDiscrete4DMatrix2x2CommutatorAnticommutatorJordanSplitBridge
