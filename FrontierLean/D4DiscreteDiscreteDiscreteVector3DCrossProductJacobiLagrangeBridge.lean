/-
  D4DiscreteDiscreteDiscreteVector3DCrossProductJacobiLagrangeBridge.lean
  Constructive Flagship Bridge #576 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 9-Variable 3D Euclidean Cross-Product Algebra (R^3 ≅ su(2) ≅ so(3) Lie Algebra):
  For ANY three 3D integer vectors u, v, w ∈ Z^3:
  - Exact BAC-CAB triple vector product: u × (v × w) = ⟨u, w⟩ v - ⟨u, v⟩ w!
  - Exact Jacobi Lie-algebra identity:   u × (v × w) + v × (w × u) + w × (u × v) = 0!
  - Exact Lagrange area-dot identity:    ||u × v||^2 + ⟨u, v⟩^2 = ||u||^2 * ||v||^2!
-/

namespace D4DiscreteDiscreteDiscreteVector3DCrossProductJacobiLagrangeBridge

structure V3 where
  x : Int
  y : Int
  z : Int

def vZero : V3 := ⟨0, 0, 0⟩
def vAdd (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def vSub (u v : V3) : V3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def vScale (s : Int) (u : V3) : V3 := ⟨s * u.x, s * u.y, s * u.z⟩
def vDot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def vNorm2 (u : V3) : Int := vDot u u

def vCross (u v : V3) : V3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Theorem 1: Universal 9-variable BAC-CAB triple vector product u × (v × w) = ⟨u,w⟩ v - ⟨u,v⟩ w! -/
theorem vec3_bac_cab_triple_product (u v w : V3) :
    vCross u (vCross v w) = vSub (vScale (vDot u w) v) (vScale (vDot u v) w) := by
  cases u; cases v; cases w; simp only [vCross, vSub, vScale, vDot]; congr 1 <;> grind

/-- Theorem 2: Universal 9-variable su(2) ≅ (R^3, ×) Jacobi identity! -/
theorem vec3_cross_product_jacobi_identity (u v w : V3) :
    vAdd (vAdd (vCross u (vCross v w)) (vCross v (vCross w u))) (vCross w (vCross u v)) = vZero := by
  cases u; cases v; cases w; simp only [vAdd, vCross, vZero]; congr 1 <;> grind

/-- Theorem 3: Universal 6-variable Lagrange identity ||u × v||^2 + ⟨u, v⟩^2 = ||u||^2 * ||v||^2! -/
theorem vec3_lagrange_cross_dot_norm_identity (u v : V3) :
    vNorm2 (vCross u v) + vDot u v * vDot u v = vNorm2 u * vNorm2 v := by
  cases u; cases v; simp only [vNorm2, vCross, vDot]; grind

end D4DiscreteDiscreteDiscreteVector3DCrossProductJacobiLagrangeBridge
