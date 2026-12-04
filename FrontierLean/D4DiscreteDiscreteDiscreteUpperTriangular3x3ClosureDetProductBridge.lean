/-
  D4DiscreteDiscreteDiscreteUpperTriangular3x3ClosureDetProductBridge.lean
  Constructive Flagship Bridge #765 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 12-Variable 3x3 Upper-Triangular Matrix Borel Subalgebra (Foundational for LU / Cholesky / Iwasawa):
  For ANY two 3x3 upper-triangular matrices U, V (6 variables each = 12 variables total):
  - Exact closure: U * V is upper-triangular with diagonal entries (u11 v11, u22 v22, u33 v33)!
  - Exact determinant multiplicativity: det(U * V) = (u11 u22 u33) * (v11 v22 v33) = det(U) * det(V)!
  - Exact unipotent nilpotency: when u11 = u22 = u33 = 0, U^3 = 0 across ALL 9 entries (Heisenberg group)!
-/

namespace D4DiscreteDiscreteDiscreteUpperTriangular3x3ClosureDetProductBridge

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

def up3 (d1 u12 u13 d2 u23 d3 : Int) : M3 :=
  ⟨d1, u12, u13, 0, d2, u23, 0, 0, d3⟩

def mmul (X Y : M3) : M3 :=
  ⟨X.a11*Y.a11 + X.a12*Y.a21 + X.a13*Y.a31, X.a11*Y.a12 + X.a12*Y.a22 + X.a13*Y.a32, X.a11*Y.a13 + X.a12*Y.a23 + X.a13*Y.a33,
   X.a21*Y.a11 + X.a22*Y.a21 + X.a23*Y.a31, X.a21*Y.a12 + X.a22*Y.a22 + X.a23*Y.a32, X.a21*Y.a13 + X.a22*Y.a23 + X.a23*Y.a33,
   X.a31*Y.a11 + X.a32*Y.a21 + X.a33*Y.a31, X.a31*Y.a12 + X.a32*Y.a22 + X.a33*Y.a32, X.a31*Y.a13 + X.a32*Y.a23 + X.a33*Y.a33⟩

def mdet (X : M3) : Int :=
  X.a11 * (X.a22 * X.a33 - X.a23 * X.a32) -
  X.a12 * (X.a21 * X.a33 - X.a23 * X.a31) +
  X.a13 * (X.a21 * X.a32 - X.a22 * X.a31)

/-- Theorem 1: Universal 12-variable Borel upper-triangular closure (lower entries = 0 & diag = product)! -/
theorem upper_triangular_3x3_closure_all_12_vars
    (u1 u12 u13 u2 u23 u3 v1 v12 v13 v2 v23 v3 : Int) :
    let P := mmul (up3 u1 u12 u13 u2 u23 u3) (up3 v1 v12 v13 v2 v23 v3)
    P.a21 = 0 ∧ P.a31 = 0 ∧ P.a32 = 0 ∧
    P.a11 = u1 * v1 ∧ P.a22 = u2 * v2 ∧ P.a33 = u3 * v3 := by
  simp only [mmul, up3]; repeat' constructor <;> grind

/-- Theorem 2: Universal upper-triangular determinant = diagonal product & det(U*V) = det(U)*det(V)! -/
theorem upper_triangular_3x3_det_multiplicative_all_12_vars
    (u1 u12 u13 u2 u23 u3 v1 v12 v13 v2 v23 v3 : Int) :
    let U := up3 u1 u12 u13 u2 u23 u3
    let V := up3 v1 v12 v13 v2 v23 v3
    mdet U = u1 * u2 * u3 ∧ mdet (mmul U V) = mdet U * mdet V := by
  simp only [mdet, mmul, up3]; constructor <;> grind

/-- Theorem 3: Universal strictly-upper-triangular Heisenberg nilpotency N^3 = 0 across all 9 entries! -/
theorem heisenberg_strictly_upper_3x3_nilpotent_cube_zero (a b c : Int) :
    let N := up3 0 a b 0 c 0
    mmul (mmul N N) N = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  simp only [mmul, up3]; congr 1 <;> grind

end D4DiscreteDiscreteDiscreteUpperTriangular3x3ClosureDetProductBridge
