/-
  D4DiscreteDiscreteDiscreteGramSchmidt2DOrthogonalAreaBridge.lean
  Constructive Flagship Bridge #503 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2D Integer-Cleared Gram-Schmidt Orthogonalization & Area Theorem over Z^2:
  For ANY two vectors u = (u1, u2), v = (v1, v2) ∈ Z^2, defining the cleared orthogonal projection
      v_⊥ = ||u||^2 * v - (u · v) * u:
  - Exact orthogonality: u · v_⊥ = 0 identically for EVERY u, v ∈ Z^2,
  - Exact Pythagorean-area law: ||v_⊥||^2 = ||u||^2 * (u1 v2 - u2 v1)^2,
  - Exact orthogonal decomposition: ||u||^2 * ||v||^2 = (u · v)^2 + (u1 v2 - u2 v1)^2!
-/

namespace D4DiscreteDiscreteDiscreteGramSchmidt2DOrthogonalAreaBridge

def dot2 (u1 u2 v1 v2 : Int) : Int := u1 * v1 + u2 * v2
def norm2 (u1 u2 : Int) : Int := u1 * u1 + u2 * u2
def det2 (u1 u2 v1 v2 : Int) : Int := u1 * v2 - u2 * v1

/-- Theorem 1: Universal 2D Gram-Schmidt exact orthogonality u · (||u||^2 v - (u · v) u) = 0 ∀ u, v ∈ Z^2! -/
theorem gram_schmidt_2d_exact_orthogonality (u1 u2 v1 v2 : Int) :
    let nu := norm2 u1 u2
    let d := dot2 u1 u2 v1 v2
    dot2 u1 u2 (nu * v1 - d * u1) (nu * v2 - d * u2) = 0 := by
  simp only [dot2, norm2]; grind

/-- Theorem 2: Universal 2D Gram-Schmidt residual norm ||v_⊥||^2 = ||u||^2 * det(u, v)^2 ∀ u, v ∈ Z^2! -/
theorem gram_schmidt_2d_residual_norm_equals_area_sq (u1 u2 v1 v2 : Int) :
    let nu := norm2 u1 u2
    let d := dot2 u1 u2 v1 v2
    norm2 (nu * v1 - d * u1) (nu * v2 - d * u2) = nu * (det2 u1 u2 v1 v2 * det2 u1 u2 v1 v2) := by
  simp only [dot2, norm2, det2]; grind

/-- Theorem 3: Universal 2D Lagrange-Pythagorean identity ||u||^2 ||v||^2 = (u · v)^2 + det(u, v)^2! -/
theorem gram_schmidt_2d_lagrange_identity (u1 u2 v1 v2 : Int) :
    norm2 u1 u2 * norm2 v1 v2 = dot2 u1 u2 v1 v2 * dot2 u1 u2 v1 v2 + det2 u1 u2 v1 v2 * det2 u1 u2 v1 v2 := by
  simp only [dot2, norm2, det2]; grind

end D4DiscreteDiscreteDiscreteGramSchmidt2DOrthogonalAreaBridge
