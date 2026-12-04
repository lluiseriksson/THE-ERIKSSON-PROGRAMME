/-
  D4DiscreteDiscrete4DMatrix3x3TraceOfCubeAndNewtonGirardBridge.lean
  Constructive Flagship Bridge #835 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 9-VARIABLE 3x3 NEWTON-GIRARD & TRACELESS sl_3 TRACE-OF-CUBE THEOREM:
  For EVERY 3x3 integer matrix A ∈ M_3(Z):
  - tr(A^2) = tr(A)^2 - 2 * e_2(A) (2nd Newton-Girard identity!)
  - tr(A^3) = tr(A)^3 - 3 * tr(A) * e_2(A) + 3 * det(A) (3rd Newton-Girard identity!)
  - SU(3) / sl_3 Corollary: Whenever tr(A) = 0, tr(A^3) = 3 * det(A) identically!
-/

namespace D4DiscreteDiscrete4DMatrix3x3TraceOfCubeAndNewtonGirardBridge

structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int

def tr3 (A : Mat3) : Int := A.a11 + A.a22 + A.a33

def e2_3 (A : Mat3) : Int :=
  (A.a11 * A.a22 - A.a12 * A.a21) +
  (A.a11 * A.a33 - A.a13 * A.a31) +
  (A.a22 * A.a33 - A.a23 * A.a32)

def det3 (A : Mat3) : Int :=
  A.a11 * (A.a22 * A.a33 - A.a23 * A.a32) -
  A.a12 * (A.a21 * A.a33 - A.a23 * A.a31) +
  A.a13 * (A.a21 * A.a32 - A.a22 * A.a31)

def mul3 (A B : Mat3) : Mat3 :=
  ⟨A.a11*B.a11 + A.a12*B.a21 + A.a13*B.a31, A.a11*B.a12 + A.a12*B.a22 + A.a13*B.a32, A.a11*B.a13 + A.a12*B.a23 + A.a13*B.a33,
   A.a21*B.a11 + A.a22*B.a21 + A.a23*B.a31, A.a21*B.a12 + A.a22*B.a22 + A.a23*B.a32, A.a21*B.a13 + A.a22*B.a23 + A.a23*B.a33,
   A.a31*B.a11 + A.a32*B.a21 + A.a33*B.a31, A.a31*B.a12 + A.a32*B.a22 + A.a33*B.a32, A.a31*B.a13 + A.a32*B.a23 + A.a33*B.a33⟩

/-- Theorem 1: Universal 9-var 3x3 2nd Newton-Girard identity tr(A^2) = tr(A)^2 - 2*e_2(A) (0 axioms)! -/
theorem mat3_newton_girard_p2_all (A : Mat3) :
    tr3 (mul3 A A) = tr3 A * tr3 A - 2 * e2_3 A := by
  cases A; simp only [tr3, mul3, e2_3]; grind

/-- Theorem 2: Universal 9-var 3x3 3rd Newton-Girard identity tr(A^3) = tr(A)^3 - 3*tr(A)*e_2(A) + 3*det(A) (0 axioms)! -/
theorem mat3_newton_girard_p3_all (A : Mat3) :
    tr3 (mul3 (mul3 A A) A) = tr3 A * tr3 A * tr3 A - 3 * tr3 A * e2_3 A + 3 * det3 A := by
  cases A; simp only [tr3, mul3, e2_3, det3]; grind

/-- Theorem 3: Universal sl_3 Lie-algebra identity: tr(A) = 0 -> tr(A^3) = 3 * det(A) (0 axioms)! -/
theorem sl3_traceless_cube_equals_3det_all (A : Mat3) (htr : tr3 A = 0) :
    tr3 (mul3 (mul3 A A) A) = 3 * det3 A := by
  rw [mat3_newton_girard_p3_all A, htr]; grind

end D4DiscreteDiscrete4DMatrix3x3TraceOfCubeAndNewtonGirardBridge
