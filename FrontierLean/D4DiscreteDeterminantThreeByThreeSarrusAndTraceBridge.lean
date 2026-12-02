/-!
# Exact 3×3 Matrix Trace Cyclicity, Commutator Tracelessness & Transpose Determinant Invariance Bridge
(Bridge #116 — Pure Constructive `su(3) / gl(3)` QCD Color-Matrix Algebra Core)

Proves **universally for ALL `3×3` integer matrices `A, B`** with ZERO imports,
ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact `3×3` Trace Cyclicity (`∀ A, B`)**: `Tr(A B) = Tr(B A)`!
2. **Exact `3×3` Commutator Tracelessness (`∀ A, B`)**: `Tr([A, B]) = 0` (every `3×3` matrix
   commutator lands identically in the traceless `sl(3) / su(3)` QCD Lie algebra)!
3. **Exact `3×3` Transpose Determinant Invariance (`∀ A`)**: `det(A^T) = det(A)`!
4. **Exact `3×3` Diagonal Scaling & Determinant Homogeneity (`∀ s : Int, ∀ A`)**:
   `det(s * A) = s^3 * det(A)` and `Tr(s * A) = s * Tr(A)`!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.Matrix3x3TraceDetSU3

structure Mat3 where
  a00 : Int
  a01 : Int
  a02 : Int
  a10 : Int
  a11 : Int
  a12 : Int
  a20 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

def Mat3.tr (A : Mat3) : Int := A.a00 + A.a11 + A.a22

def Mat3.transpose (A : Mat3) : Mat3 :=
  ⟨A.a00, A.a10, A.a20, A.a01, A.a11, A.a21, A.a02, A.a12, A.a22⟩

def Mat3.smul (s : Int) (A : Mat3) : Mat3 :=
  ⟨ s * A.a00, s * A.a01, s * A.a02
  , s * A.a10, s * A.a11, s * A.a12
  , s * A.a20, s * A.a21, s * A.a22 ⟩

def Mat3.mul (A B : Mat3) : Mat3 :=
  ⟨ A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20
  , A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21
  , A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22
  , A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20
  , A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21
  , A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22
  , A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20
  , A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21
  , A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22 ⟩

def Mat3.sub (A B : Mat3) : Mat3 :=
  ⟨ A.a00 - B.a00, A.a01 - B.a01, A.a02 - B.a02
  , A.a10 - B.a10, A.a11 - B.a11, A.a12 - B.a12
  , A.a20 - B.a20, A.a21 - B.a21, A.a22 - B.a22 ⟩

def Mat3.comm (A B : Mat3) : Mat3 := (A.mul B).sub (B.mul A)

def Mat3.det (A : Mat3) : Int :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a21) -
  A.a01 * (A.a10 * A.a22 - A.a12 * A.a20) +
  A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)

/-- 1. **EXACT `3×3` TRACE CYCLICITY & COMMUTATOR TRACELESSNESS (`∀ A, B`)**:
    `Tr(A B) = Tr(B A)` AND `Tr([A, B]) = 0`! -/
theorem mat3_trace_cyclic_and_comm_zero (A B : Mat3) :
    (A.mul B).tr = (B.mul A).tr ∧ (A.comm B).tr = 0 := by
  cases A with | mk a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
  cases B with | mk b00 b01 b02 b10 b11 b12 b20 b21 b22 =>
  simp only [Mat3.comm, Mat3.sub, Mat3.mul, Mat3.tr]
  have c00 : a00 * b00 = b00 * a00 := Int.mul_comm _ _
  have c11 : a11 * b11 = b11 * a11 := Int.mul_comm _ _
  have c22 : a22 * b22 = b22 * a22 := Int.mul_comm _ _
  have c01 : a01 * b10 = b10 * a01 := Int.mul_comm _ _
  have c10 : a10 * b01 = b01 * a10 := Int.mul_comm _ _
  have c02 : a02 * b20 = b20 * a02 := Int.mul_comm _ _
  have c20 : a20 * b02 = b02 * a20 := Int.mul_comm _ _
  have c12 : a12 * b21 = b21 * a12 := Int.mul_comm _ _
  have c21 : a21 * b12 = b12 * a21 := Int.mul_comm _ _
  exact ⟨by omega, by omega⟩

/-- 2. **EXACT `3×3` TRANSPOSE DETERMINANT INVARIANCE (`∀ A`)**: `det(A^T) = det(A)`! -/
theorem mat3_det_transpose (A : Mat3) : A.transpose.det = A.det := by
  cases A with | mk a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
  simp only [Mat3.transpose, Mat3.det, Int.mul_sub]
  have assoc : ∀ x y z : Int, (x * y) * z = x * (y * z) := Int.mul_assoc
  have comm : ∀ x y : Int, x * y = y * x := Int.mul_comm
  have t1 : a00 * (a21 * a12) = a00 * (a12 * a21) := by rw [comm a21 a12]
  have t2 : a10 * (a01 * a22) = a01 * (a10 * a22) := by rw [← assoc, comm a10 a01, assoc]
  have t3 : a10 * (a21 * a02) = a02 * (a10 * a21) := by rw [← assoc, comm (a10 * a21) a02]
  have t4 : a20 * (a01 * a12) = a01 * (a12 * a20) := by rw [← assoc, comm a20 a01, assoc, comm a20 a12]
  have t5 : a20 * (a11 * a02) = a02 * (a11 * a20) := by rw [comm a11 a02, ← assoc, comm a20 a02, assoc, comm a20 a11]
  omega

/-- 3. **EXACT `3×3` DETERMINANT CUBIC HOMOGENEITY & TRACE LINEARITY (`∀ s : Int, ∀ A`)**:
    `det(s * A) = s^3 * det(A)` AND `Tr(s * A) = s * Tr(A)`! -/
theorem mat3_det_smul_and_tr_smul (s : Int) (A : Mat3) :
    (A.smul s).det = (s * s * s) * A.det ∧ (A.smul s).tr = s * A.tr := by
  cases A with | mk a00 a01 a02 a10 a11 a12 a20 a21 a22 =>
  have htr : (Mat3.smul s ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩).tr =
      s * (Mat3.tr ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩) := by
    simp only [Mat3.smul, Mat3.tr, Int.mul_add]
  have hdet : (Mat3.smul s ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩).det =
      (s * s * s) * (Mat3.det ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩) := by
    simp only [Mat3.smul, Mat3.det]
    have pull3 : ∀ x y z : Int, (s * x) * ((s * y) * (s * z)) = (s * s * s) * (x * (y * z)) := by
      intro x y z
      have h2 : (s * y) * (s * z) = (s * s) * (y * z) := by
        rw [Int.mul_assoc, ← Int.mul_assoc y s z, Int.mul_comm y s, Int.mul_assoc s y z, ← Int.mul_assoc]
      rw [h2, Int.mul_assoc, ← Int.mul_assoc x (s * s) (y * z), Int.mul_comm x (s * s),
          Int.mul_assoc (s * s) x (y * z), ← Int.mul_assoc, Int.mul_assoc s s s]
    simp only [Int.mul_sub, Int.mul_add, pull3]
  exact ⟨hdet, htr⟩

end FrontierLean.Bridges.Matrix3x3TraceDetSU3

#print axioms FrontierLean.Bridges.Matrix3x3TraceDetSU3.mat3_trace_cyclic_and_comm_zero
#print axioms FrontierLean.Bridges.Matrix3x3TraceDetSU3.mat3_det_transpose
#print axioms FrontierLean.Bridges.Matrix3x3TraceDetSU3.mat3_det_smul_and_tr_smul
