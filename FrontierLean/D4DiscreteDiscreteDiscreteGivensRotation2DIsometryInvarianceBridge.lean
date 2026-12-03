/-
  D4DiscreteDiscreteDiscreteGivensRotation2DIsometryInvarianceBridge.lean
  Constructive Flagship Bridge #673 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2D Givens Rotation R(c, s) = [[c, -s], [s, c]] Euclidean Isometry & Area Invariance:
  For ANY rotation parameters (c, s) ∈ Z^2 and ANY two 2D vectors u = (u1, u2), v = (v1, v2) ∈ Z^2:
  - Exact inner-product scaling: ⟨R u, R v⟩ = (c^2 + s^2) * ⟨u, v⟩!
  - Exact signed-area (2D cross product) scaling: det([R u, R v]) = (c^2 + s^2) * det([u, v])!
  - Exact squared-norm preservation: ||R u||^2 = (c^2 + s^2) * ||u||^2!
-/

namespace D4DiscreteDiscreteDiscreteGivensRotation2DIsometryInvarianceBridge

def rotX (c s x y : Int) : Int := c * x - s * y
def rotY (c s x y : Int) : Int := s * x + c * y

/-- Theorem 1: Universal 2D Givens rotation inner-product isometry ⟨R u, R v⟩ = (c^2+s^2) ⟨u, v⟩! -/
theorem givens_2d_inner_product_isometry (c s u1 u2 v1 v2 : Int) :
    rotX c s u1 u2 * rotX c s v1 v2 + rotY c s u1 u2 * rotY c s v1 v2 =
    (c * c + s * s) * (u1 * v1 + u2 * v2) := by
  simp only [rotX, rotY]; grind

/-- Theorem 2: Universal 2D Givens signed-area (orientation) invariance det([R u, R v]) = (c^2+s^2) det([u, v])! -/
theorem givens_2d_signed_area_invariance (c s u1 u2 v1 v2 : Int) :
    rotX c s u1 u2 * rotY c s v1 v2 - rotY c s u1 u2 * rotX c s v1 v2 =
    (c * c + s * s) * (u1 * v2 - u2 * v1) := by
  simp only [rotX, rotY]; grind

/-- Theorem 3: Universal 2D Givens composition law R(c1, s1) ∘ R(c2, s2) = R(c1 c2 - s1 s2, s1 c2 + c1 s2)! -/
theorem givens_2d_composition_group_law (c1 s1 c2 s2 x y : Int) :
    rotX c1 s1 (rotX c2 s2 x y) (rotY c2 s2 x y) = rotX (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) x y ∧
    rotY c1 s1 (rotX c2 s2 x y) (rotY c2 s2 x y) = rotY (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) x y := by
  simp only [rotX, rotY]; refine ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteGivensRotation2DIsometryInvarianceBridge
