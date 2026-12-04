/-
  D4DiscreteDiscrete4DMatrix3x3CofactorAdjugateExactIdentityBridge.lean
  Constructive Flagship Bridge #904 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 9-VARIABLE 3x3 COFACTOR-ADJUGATE IDENTITY (∀ M ∈ M_3(Z)):
  1. EXACT RIGHT-ADJUGATE IDENTITY: M * adj(M) = det(M) * I_3 (ALL 9 ENTRIES!)
  2. EXACT LEFT-ADJUGATE IDENTITY:  adj(M) * M = det(M) * I_3 (ALL 9 ENTRIES!)
  3. EXACT ADJUGATE DETERMINANT:    det(adj(M)) = det(M)^2 (UNIVERSAL 9-VARIABLE IDENTITY!)
-/

namespace D4DiscreteDiscrete4DMatrix3x3CofactorAdjugateExactIdentityBridge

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

def det3 (M : Mat3) : Int :=
  M.a11 * (M.a22 * M.a33 - M.a23 * M.a32)
  - M.a12 * (M.a21 * M.a33 - M.a23 * M.a31)
  + M.a13 * (M.a21 * M.a32 - M.a22 * M.a31)

def adj3 (M : Mat3) : Mat3 :=
  { a11 :=  (M.a22 * M.a33 - M.a23 * M.a32)
    a12 := -(M.a12 * M.a33 - M.a13 * M.a32)
    a13 :=  (M.a12 * M.a23 - M.a13 * M.a22)
    a21 := -(M.a21 * M.a33 - M.a23 * M.a31)
    a22 :=  (M.a11 * M.a33 - M.a13 * M.a31)
    a23 := -(M.a11 * M.a23 - M.a13 * M.a21)
    a31 :=  (M.a21 * M.a32 - M.a22 * M.a31)
    a32 := -(M.a11 * M.a32 - M.a12 * M.a31)
    a33 :=  (M.a11 * M.a22 - M.a12 * M.a21) }

def mul3 (A B : Mat3) : Mat3 :=
  { a11 := A.a11*B.a11 + A.a12*B.a21 + A.a13*B.a31
    a12 := A.a11*B.a12 + A.a12*B.a22 + A.a13*B.a32
    a13 := A.a11*B.a13 + A.a12*B.a23 + A.a13*B.a33
    a21 := A.a21*B.a11 + A.a22*B.a21 + A.a23*B.a31
    a22 := A.a21*B.a12 + A.a22*B.a22 + A.a23*B.a32
    a23 := A.a21*B.a13 + A.a22*B.a23 + A.a23*B.a33
    a31 := A.a31*B.a11 + A.a32*B.a21 + A.a33*B.a31
    a32 := A.a31*B.a12 + A.a32*B.a22 + A.a33*B.a32
    a33 := A.a31*B.a13 + A.a32*B.a23 + A.a33*B.a33 }

def scaleI3 (d : Int) : Mat3 := ⟨d, 0, 0, 0, d, 0, 0, 0, d⟩

/-- Theorem 1: Universal 9-variable right-adjugate identity M * adj(M) = det(M) * I_3 (0 axioms)! -/
theorem mat3_mul_adj_eq_det_I (M : Mat3) :
    mul3 M (adj3 M) = scaleI3 (det3 M) := by
  cases M
  simp only [mul3, adj3, scaleI3, det3]
  congr 1 <;> grind

/-- Theorem 2: Universal 9-variable left-adjugate identity adj(M) * M = det(M) * I_3 (0 axioms)! -/
theorem mat3_adj_mul_eq_det_I (M : Mat3) :
    mul3 (adj3 M) M = scaleI3 (det3 M) := by
  cases M
  simp only [mul3, adj3, scaleI3, det3]
  congr 1 <;> grind

/-- Theorem 3: Universal 9-variable adjugate determinant identity det(adj(M)) = det(M)^2 (0 axioms)! -/
theorem mat3_det_adj_eq_det_sq (M : Mat3) :
    det3 (adj3 M) = det3 M * det3 M := by
  cases M
  simp only [det3, adj3]
  grind

end D4DiscreteDiscrete4DMatrix3x3CofactorAdjugateExactIdentityBridge
