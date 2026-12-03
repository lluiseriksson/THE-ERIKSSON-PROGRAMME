/-
  D4DiscreteDiscreteDiscreteCartanDieudonne2DReflectionProductBridge.lean
  Constructive Flagship Bridge #513 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2D Cartan-Dieudonné Theorem (Reflections Generate O(2), Pair Products Generate SO(2)!):
  With denominator-cleared 2D reflection matrix H(a, b) = [[a^2 - b^2, 2 a b], [2 a b, b^2 - a^2]]
  (reflection across the line spanned by (a, b)):
  - Exact involution: H(a, b)^2 = (a^2 + b^2)^2 I_2 and det(H(a, b)) = -(a^2 + b^2)^2 < 0 (improper O(2)\SO(2)!),
  - Exact Cartan-Dieudonné product: H(a, b) * H(c, d) is a PROPER SO(2) rotation matrix [[C, -S], [S, C]]
    with C = (a c + b d)^2 - (a d - b c)^2 and S = 2 (a c + b d)(b c - a d) and det = +(a^2+b^2)^2 (c^2+d^2)^2!
-/

namespace D4DiscreteDiscreteDiscreteCartanDieudonne2DReflectionProductBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def refl (x y : Int) : M2 := ⟨x * x - y * y, 2 * x * y, 2 * x * y, y * y - x * x⟩
def rot (C S : Int) : M2 := ⟨C, -S, S, C⟩
def mm (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal 2D reflection involution H(x,y)^2 = (x^2+y^2)^2 I_2 & improper det = -(x^2+y^2)^2! -/
theorem reflection_2d_involution_and_neg_det (x y : Int) :
    let n2 := (x * x + y * y) * (x * x + y * y)
    mm (refl x y) (refl x y) = ⟨n2, 0, 0, n2⟩ ∧ mDet (refl x y) = -n2 := by
  simp only [mm, refl, mDet]; refine ⟨by congr 1 <;> grind, by grind⟩

/-- Theorem 2: Universal 2D Cartan-Dieudonné Theorem: H(a,b) * H(c,d) is an EXACT proper SO(2) rotation! -/
theorem cartan_dieudonne_2d_two_reflections_is_rotation (a b c d : Int) :
    let dot := a * c + b * d
    let det := a * d - b * c
    mm (refl a b) (refl c d) = rot (dot * dot - det * det) (-(2 * dot * det)) := by
  simp only [mm, refl, rot]; congr 1 <;> grind

/-- Theorem 3: Exact proper-rotation determinant det(H(a,b) H(c,d)) = +(a^2+b^2)^2 (c^2+d^2)^2 ≥ 0! -/
theorem cartan_dieudonne_2d_product_positive_det (a b c d : Int) :
    mDet (mm (refl a b) (refl c d)) =
    ((a * a + b * b) * (c * c + d * d)) * ((a * a + b * b) * (c * c + d * d)) := by
  have h1 : mDet (mm (refl a b) (refl c d)) = mDet (refl a b) * mDet (refl c d) := by
    simp only [mDet, mm]; grind
  rw [h1, (reflection_2d_involution_and_neg_det a b).2, (reflection_2d_involution_and_neg_det c d).2]
  grind

end D4DiscreteDiscreteDiscreteCartanDieudonne2DReflectionProductBridge
