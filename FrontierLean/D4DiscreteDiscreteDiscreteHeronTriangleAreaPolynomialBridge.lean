/-
  D4DiscreteDiscreteDiscreteHeronTriangleAreaPolynomialBridge.lean
  Constructive Flagship Bridge #472 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Heron Triangle-Area Polynomial Identity (4D D_4 Triangular Plaquette Area Geometry):
  For ANY side lengths (a, b, c) ∈ Z^3:
  - Universal Heron factorization:
      (a + b + c)(-a + b + c)(a - b + c)(a + b - c) = 2(a^2 b^2 + b^2 c^2 + c^2 a^2) - (a^4 + b^4 + c^4),
  - Exact equilateral specialization (a = b = c = L): 16 A^2 = 3 L^4 (exact D_4 triangle area √3/4 L^2!),
  - Exact right-triangle Pythagoras specialization (a^2 + b^2 = c^2): 16 A^2 = 4 a^2 b^2 = (2 a b)^2!
-/

namespace D4DiscreteDiscreteDiscreteHeronTriangleAreaPolynomialBridge

def heron16 (a b c : Int) : Int :=
  (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)

/-- Theorem 1: Universal Heron polynomial identity 16 A^2 = 2(a^2 b^2 + b^2 c^2 + c^2 a^2) - (a^4 + b^4 + c^4)! -/
theorem heron_polynomial_expansion (a b c : Int) :
    heron16 a b c =
      2 * (a * a * (b * b) + b * b * (c * c) + c * c * (a * a)) -
      (a * a * a * a + b * b * b * b + c * c * c * c) := by
  simp only [heron16]; grind

/-- Theorem 2: Exact 4D D_4 equilateral triangle area law: a = b = c = L ⟹ 16 A^2 = 3 L^4 (A = √3/4 L^2)! -/
theorem heron_equilateral_d4_triangle_area (L : Int) :
    heron16 L L L = 3 * (L * L * L * L) := by
  simp only [heron16]; grind

/-- Theorem 3: Exact right-triangle Pythagoras specialization: a^2 + b^2 = c^2 ⟹ 16 A^2 = (2 a b)^2! -/
theorem heron_right_triangle_pythagoras (a b c : Int) (hpyth : a * a + b * b = c * c) :
    heron16 a b c = (2 * a * b) * (2 * a * b) := by
  rw [heron_polynomial_expansion]
  have hc4 : c * c * c * c = (a * a + b * b) * (a * a + b * b) := by
    have h1 : c * c * c * c = (c * c) * (c * c) := by grind
    rw [h1, hpyth]
  have hcb : b * b * (c * c) + c * c * (a * a) = (a * a + b * b) * (a * a + b * b) := by
    rw [← hpyth]; grind
  grind

end D4DiscreteDiscreteDiscreteHeronTriangleAreaPolynomialBridge
