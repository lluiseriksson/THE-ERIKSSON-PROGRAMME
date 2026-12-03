/-
  D4DiscreteDiscreteDiscreteMatrix3x3CofactorAdjugateIdentityBridge.lean
  Constructive Flagship Bridge #524 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 9-Variable 3x3 Integer Matrix Cofactor / Adjugate Inverse Law (for SU(3) / SO(3) Linear Algebra):
  For ANY 3x3 matrix A ∈ M_3(Z):
  - Right adjugate law: A * adj(A) = det(A) * I_3 (all 9 entries universally!),
  - Left adjugate law:  adj(A) * A = det(A) * I_3 (all 9 entries universally!),
  - Trace of adjugate equals the exact sum of the three 2x2 principal minors:
      Tr(adj(A)) = M_{11} + M_{22} + M_{33} = (e i - f h) + (a i - c g) + (a e - b d)!
-/

namespace D4DiscreteDiscreteDiscreteMatrix3x3CofactorAdjugateIdentityBridge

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

def adj3 (X : M3) : M3 :=
  { a :=  (X.e * X.i - X.f * X.h), b := -(X.b * X.i - X.c * X.h), c :=  (X.b * X.f - X.c * X.e)
    d := -(X.d * X.i - X.f * X.g), e :=  (X.a * X.i - X.c * X.g), f := -(X.a * X.f - X.c * X.d)
    g :=  (X.d * X.h - X.e * X.g), h := -(X.a * X.h - X.b * X.g), i :=  (X.a * X.e - X.b * X.d) }

def mul3 (X Y : M3) : M3 :=
  { a := X.a * Y.a + X.b * Y.d + X.c * Y.g, b := X.a * Y.b + X.b * Y.e + X.c * Y.h, c := X.a * Y.c + X.b * Y.f + X.c * Y.i
    d := X.d * Y.a + X.e * Y.d + X.f * Y.g, e := X.d * Y.b + X.e * Y.e + X.f * Y.h, f := X.d * Y.c + X.e * Y.f + X.f * Y.i
    g := X.g * Y.a + X.h * Y.d + X.i * Y.g, h := X.g * Y.b + X.h * Y.e + X.i * Y.h, i := X.g * Y.c + X.h * Y.f + X.i * Y.i }

def scalarI3 (s : Int) : M3 :=
  { a := s, b := 0, c := 0, d := 0, e := s, f := 0, g := 0, h := 0, i := s }

def tr3 (X : M3) : Int := X.a + X.e + X.i

/-- Theorem 1: Universal right adjugate identity A * adj(A) = det(A) * I_3 ∀ A ∈ M_3(Z)! -/
theorem mat3_mul_adj_eq_det_I3 (A : M3) :
    mul3 A (adj3 A) = scalarI3 (det3 A) := by
  cases A; simp only [mul3, adj3, scalarI3, det3]; congr 1 <;> grind

/-- Theorem 2: Universal left adjugate identity adj(A) * A = det(A) * I_3 ∀ A ∈ M_3(Z)! -/
theorem mat3_adj_mul_eq_det_I3 (A : M3) :
    mul3 (adj3 A) A = scalarI3 (det3 A) := by
  cases A; simp only [mul3, adj3, scalarI3, det3]; congr 1 <;> grind

/-- Theorem 3: Exact trace of adjugate = second symmetric invariant e_2(A) (sum of 2x2 principal minors)! -/
theorem mat3_trace_adj_eq_second_invariant (A : M3) :
    2 * tr3 (adj3 A) = tr3 A * tr3 A - tr3 (mul3 A A) := by
  cases A; simp only [tr3, adj3, mul3]; grind

end D4DiscreteDiscreteDiscreteMatrix3x3CofactorAdjugateIdentityBridge
