/-
  D4DiscreteDiscreteDiscreteMatrix3x3DetMultiplicativeAllIntBridge.lean
  Constructive Flagship Bridge #643 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 18-Variable 3x3 Matrix Determinant Multiplicativity (SU(3) / SL(3, Z) Group Closure!):
  For ANY two 3x3 integer matrices A, B ∈ M_3(Z):
  - Exact determinant homomorphism: det_3(A * B) = det_3(A) * det_3(B)!
  - Exact transpose invariance:     det_3(A^T) = det_3(A)!
  - Exact cubic scalar homogeneity: det_3(s * A) = s^3 * det_3(A)  ∀ s ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteMatrix3x3DetMultiplicativeAllIntBridge

structure M3 where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  g : Int
  h : Int
  i : Int

def det3 (X : M3) : Int :=
  X.a * (X.e * X.i - X.f * X.h) -
  X.b * (X.d * X.i - X.f * X.g) +
  X.c * (X.d * X.h - X.e * X.g)

def mul3 (X Y : M3) : M3 :=
  { a := X.a * Y.a + X.b * Y.d + X.c * Y.g, b := X.a * Y.b + X.b * Y.e + X.c * Y.h, c := X.a * Y.c + X.b * Y.f + X.c * Y.i
    d := X.d * Y.a + X.e * Y.d + X.f * Y.g, e := X.d * Y.b + X.e * Y.e + X.f * Y.h, f := X.d * Y.c + X.e * Y.f + X.f * Y.i
    g := X.g * Y.a + X.h * Y.d + X.i * Y.g, h := X.g * Y.b + X.h * Y.e + X.i * Y.h, i := X.g * Y.c + X.h * Y.f + X.i * Y.i }

def trans3 (X : M3) : M3 :=
  { a := X.a, b := X.d, c := X.g
    d := X.b, e := X.e, f := X.h
    g := X.c, h := X.f, i := X.i }

def scale3 (s : Int) (X : M3) : M3 :=
  { a := s * X.a, b := s * X.b, c := s * X.c
    d := s * X.d, e := s * X.e, f := s * X.f
    g := s * X.g, h := s * X.h, i := s * X.i }

/-- Theorem 1: Universal 18-variable 3x3 determinant multiplicativity det(A * B) = det(A) * det(B)! -/
theorem mat3_det_multiplicative_all_18_vars (A B : M3) :
    det3 (mul3 A B) = det3 A * det3 B := by
  cases A; cases B; simp only [det3, mul3]; grind

/-- Theorem 2: Universal 9-variable 3x3 transpose determinant invariance det(A^T) = det(A)! -/
theorem mat3_det_transpose_invariant (A : M3) :
    det3 (trans3 A) = det3 A := by
  cases A; simp only [det3, trans3]; grind

/-- Theorem 3: Universal 3x3 cubic scalar homogeneity det(s * A) = s^3 * det(A) ∀ s ∈ Z! -/
theorem mat3_det_cubic_homogeneity (s : Int) (A : M3) :
    det3 (scale3 s A) = s * s * s * det3 A := by
  cases A; simp only [det3, scale3]; grind

end D4DiscreteDiscreteDiscreteMatrix3x3DetMultiplicativeAllIntBridge
