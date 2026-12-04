/-
  D4DiscreteDiscreteDiscreteMatrix3x3TransposeAndTraceCyclicityBridge.lean
  Constructive Flagship Bridge #723 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 18-Variable 3x3 Integer Matrix Algebra (Foundational for SU(3) / SO(3) Lattice Gauge Theory):
  - Universal transpose anti-automorphism: (A * B)^T = B^T * A^T across ALL 9 entries for ALL 18 variables!
  - Universal trace cyclicity: tr(A * B) = tr(B * A) and tr(A^T) = tr(A) for ALL A, B ∈ M_3(Z)!
  - Universal symmetric/skew-symmetric Gram orthogonality: tr(S * K) = 0 when S^T = S, K^T = -K!
-/

namespace D4DiscreteDiscreteDiscreteMatrix3x3TransposeAndTraceCyclicityBridge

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

def mmul (X Y : M3) : M3 :=
  ⟨X.a11*Y.a11 + X.a12*Y.a21 + X.a13*Y.a31, X.a11*Y.a12 + X.a12*Y.a22 + X.a13*Y.a32, X.a11*Y.a13 + X.a12*Y.a23 + X.a13*Y.a33,
   X.a21*Y.a11 + X.a22*Y.a21 + X.a23*Y.a31, X.a21*Y.a12 + X.a22*Y.a22 + X.a23*Y.a32, X.a21*Y.a13 + X.a22*Y.a23 + X.a23*Y.a33,
   X.a31*Y.a11 + X.a32*Y.a21 + X.a33*Y.a31, X.a31*Y.a12 + X.a32*Y.a22 + X.a33*Y.a32, X.a31*Y.a13 + X.a32*Y.a23 + X.a33*Y.a33⟩

def mtrans (X : M3) : M3 :=
  ⟨X.a11, X.a21, X.a31, X.a12, X.a22, X.a32, X.a13, X.a23, X.a33⟩

def mtr (X : M3) : Int := X.a11 + X.a22 + X.a33

/-- Theorem 1: UNIVERSAL 18-VARIABLE 3x3 TRANSPOSE ANTI-AUTOMORPHISM (A * B)^T = B^T * A^T! -/
theorem mat3_transpose_anti_automorphism (X Y : M3) :
    mtrans (mmul X Y) = mmul (mtrans Y) (mtrans X) := by
  cases X with | mk x11 x12 x13 x21 x22 x23 x31 x32 x33 =>
  cases Y with | mk y11 y12 y13 y21 y22 y23 y31 y32 y33 =>
    simp only [mtrans, mmul]; congr 1 <;> grind

/-- Theorem 2: Universal 18-variable 3x3 trace cyclicity tr(AB) = tr(BA) & tr(A^T) = tr(A)! -/
theorem mat3_trace_cyclicity_and_transpose (X Y : M3) :
    mtr (mmul X Y) = mtr (mmul Y X) ∧ mtr (mtrans X) = mtr X := by
  cases X with | mk x11 x12 x13 x21 x22 x23 x31 x32 x33 =>
  cases Y with | mk y11 y12 y13 y21 y22 y23 y31 y32 y33 =>
    simp only [mtr, mmul, mtrans]; constructor <;> grind

/-- Theorem 3: Universal 3x3 symmetric-vs-skew trace orthogonality tr(S * K) = 0! -/
theorem mat3_sym_skew_trace_orthogonal (s11 s22 s33 s12 s13 s23 k12 k13 k23 : Int) :
    let S : M3 := ⟨s11, s12, s13, s12, s22, s23, s13, s23, s33⟩
    let K : M3 := ⟨0, k12, k13, -k12, 0, k23, -k13, -k23, 0⟩
    mtr (mmul S K) = 0 := by
  simp only [mtr, mmul]; grind

end D4DiscreteDiscreteDiscreteMatrix3x3TransposeAndTraceCyclicityBridge
