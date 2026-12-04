/-
  D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonCubicPowerBridge.lean
  Constructive Flagship Bridge #807 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-Variable 2x2 Matrix Cayley-Hamilton Power Reduction (SU(2) Wilson-Line Powers):
  For ANY A ∈ M_2(Z) with t = tr(A) and d = det(A):
  - Quadratic Cayley-Hamilton: A^2 = t * A - d * I_2
  - Cubic power reduction:     A^3 = (t^2 - d) * A - (t * d) * I_2
  - Newton-Girard trace-cube:  tr(A^3) = t^3 - 3 * t * d!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonCubicPowerBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mmul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def mtr (X : M2) : Int := X.a + X.d
def mdet (X : M2) : Int := X.a * X.d - X.b * X.c
def linComb (α β : Int) (X : M2) : M2 := ⟨α * X.a + β, α * X.b, α * X.c, α * X.d + β⟩

/-- Theorem 1: Universal Cayley-Hamilton quadratic A^2 = tr(A) A - det(A) I_2 ∀ A ∈ M_2(Z)! -/
theorem mat2_cayley_hamilton_quadratic (A : M2) :
    mmul A A = linComb (mtr A) (-mdet A) A := by
  cases A with | mk a b c d => simp only [mmul, linComb, mtr, mdet]; congr 1 <;> grind

/-- Theorem 2: Universal Cayley-Hamilton cubic A^3 = (tr^2 - det) A - (tr * det) I_2 ∀ A ∈ M_2(Z)! -/
theorem mat2_cayley_hamilton_cubic (A : M2) :
    mmul (mmul A A) A = linComb (mtr A * mtr A - mdet A) (-(mtr A * mdet A)) A := by
  cases A with | mk a b c d => simp only [mmul, linComb, mtr, mdet]; congr 1 <;> grind

/-- Theorem 3: Universal Newton-Girard trace-cube identity tr(A^3) = tr(A)^3 - 3 * tr(A) * det(A)! -/
theorem mat2_newton_girard_trace_cube (A : M2) :
    mtr (mmul (mmul A A) A) = mtr A ^ 3 - 3 * mtr A * mdet A := by
  cases A with | mk a b c d => simp only [mtr, mmul, mdet]; grind

end D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonCubicPowerBridge
