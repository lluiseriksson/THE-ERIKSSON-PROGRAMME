/-
  D4DiscreteDiscrete4DSO3CayleyTransformRationalOrthogonalityBridge.lean
  Constructive Flagship Bridge #424 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Rational Parametrization of SO(3) via the Cayley Transform R(v) = (I - [v]_x)(I + [v]_x)^{-1}:
  Clearing the positive denominator D = 1 + a^2 + b^2 + c^2 > 0 gives the exact integer matrix
  M(a,b,c) = [[1+a^2-b^2-c^2, 2(ab-c), 2(ac+b)],
              [2(ab+c), 1-a^2+b^2-c^2, 2(bc-a)],
              [2(ac-b), 2(bc+a), 1-a^2-b^2+c^2]]:
  - Exact ALL-(a,b,c) ∈ Z^3 column-norm identity: every column has squared norm D^2 = (1 + a^2 + b^2 + c^2)^2,
  - Exact ALL-(a,b,c) ∈ Z^3 column-orthogonality: all three distinct column pairs have dot product 0,
  - Exact ALL-(a,b,c) ∈ Z^3 proper-rotation determinant det(M) = D^3 > 0 (SO(3), never O(3)\SO(3))!
-/

namespace D4DiscreteDiscrete4DSO3CayleyTransformRationalOrthogonalityBridge

def D (a b c : Int) : Int := 1 + a * a + b * b + c * c

def m11 (a b c : Int) : Int := 1 + a * a - b * b - c * c
def m12 (a b c : Int) : Int := 2 * (a * b - c)
def m13 (a b c : Int) : Int := 2 * (a * c + b)
def m21 (a b c : Int) : Int := 2 * (a * b + c)
def m22 (a b c : Int) : Int := 1 - a * a + b * b - c * c
def m23 (a b c : Int) : Int := 2 * (b * c - a)
def m31 (a b c : Int) : Int := 2 * (a * c - b)
def m32 (a b c : Int) : Int := 2 * (b * c + a)
def m33 (a b c : Int) : Int := 1 - a * a - b * b + c * c

/-- Theorem 1: Exact SO(3) Cayley-transform column-norm identity ||col_i||^2 = (1 + a^2 + b^2 + c^2)^2 ∀ a,b,c ∈ Z! -/
theorem so3_cayley_column_norms (a b c : Int) :
    m11 a b c * m11 a b c + m21 a b c * m21 a b c + m31 a b c * m31 a b c = D a b c * D a b c ∧
    m12 a b c * m12 a b c + m22 a b c * m22 a b c + m32 a b c * m32 a b c = D a b c * D a b c ∧
    m13 a b c * m13 a b c + m23 a b c * m23 a b c + m33 a b c * m33 a b c = D a b c * D a b c := by
  simp only [m11, m12, m13, m21, m22, m23, m31, m32, m33, D]; grind

/-- Theorem 2: Exact SO(3) Cayley-transform pairwise column orthogonality col_i · col_j = 0 ∀ a,b,c ∈ Z! -/
theorem so3_cayley_column_orthogonality (a b c : Int) :
    m11 a b c * m12 a b c + m21 a b c * m22 a b c + m31 a b c * m32 a b c = 0 ∧
    m11 a b c * m13 a b c + m21 a b c * m23 a b c + m31 a b c * m33 a b c = 0 ∧
    m12 a b c * m13 a b c + m22 a b c * m23 a b c + m32 a b c * m33 a b c = 0 := by
  simp only [m11, m12, m13, m21, m22, m23, m31, m32, m33]; grind

/-- Theorem 3: Exact SO(3) Cayley-transform determinant det(M) = (1 + a^2 + b^2 + c^2)^3 ∀ a,b,c ∈ Z! -/
theorem so3_cayley_proper_rotation_det (a b c : Int) :
    m11 a b c * (m22 a b c * m33 a b c - m23 a b c * m32 a b c) -
    m12 a b c * (m21 a b c * m33 a b c - m23 a b c * m31 a b c) +
    m13 a b c * (m21 a b c * m32 a b c - m22 a b c * m31 a b c) =
    D a b c * D a b c * D a b c := by
  have hc1 : m22 a b c * m33 a b c - m23 a b c * m32 a b c = D a b c * m11 a b c := by
    simp only [m11, m22, m23, m32, m33, D]; grind
  have hc2 : m21 a b c * m33 a b c - m23 a b c * m31 a b c = - (D a b c * m12 a b c) := by
    simp only [m12, m21, m23, m31, m33, D]; grind
  have hc3 : m21 a b c * m32 a b c - m22 a b c * m31 a b c = D a b c * m13 a b c := by
    simp only [m13, m21, m22, m31, m32, D]; grind
  rw [hc1, hc2, hc3]
  have hr1 : m11 a b c * m11 a b c + m12 a b c * m12 a b c + m13 a b c * m13 a b c = D a b c * D a b c := by
    simp only [m11, m12, m13, D]; grind
  grind

end D4DiscreteDiscrete4DSO3CayleyTransformRationalOrthogonalityBridge
