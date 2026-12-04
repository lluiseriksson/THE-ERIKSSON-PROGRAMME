/-
  D4DiscreteDiscrete4DVector3DScalarTripleAndLagrangeJacobiBridge.lean
  Constructive Flagship Bridge #745 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 9-Variable 3D Vector Algebra (Foundational for Color-Electric/Magnetic Fields E, B in 4D YM):
  - Universal BAC-CAB identity: u × (v × w) = (u · w) v - (u · v) w  ∀ u, v, w ∈ Z^3!
  - Universal scalar triple-product cyclicity: u · (v × w) = v · (w × u) = w · (u × v)!
  - Universal Lagrange-Pythagoras norm identity: ‖u × v‖^2 + (u · v)^2 = ‖u‖^2 ‖v‖^2!
-/

namespace D4DiscreteDiscrete4DVector3DScalarTripleAndLagrangeJacobiBridge

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def vdot (u v : V3) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def vcross (u v : V3) : V3 := ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩
def vscale (c : Int) (u : V3) : V3 := ⟨c * u.x, c * u.y, c * u.z⟩
def vsub (u v : V3) : V3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

/-- Theorem 1: Universal 9-variable BAC-CAB identity u × (v × w) = (u·w) v - (u·v) w ∀ u, v, w ∈ Z^3! -/
theorem vec3_bac_cab_all_9_vars (u v w : V3) :
    vcross u (vcross v w) = vsub (vscale (vdot u w) v) (vscale (vdot u v) w) := by
  cases u with | mk ux uy uz => cases v with | mk vx vy vz => cases w with | mk wx wy wz =>
    simp only [vcross, vsub, vscale, vdot]; congr 1 <;> grind

/-- Theorem 2: Universal 9-variable scalar triple-product cyclicity u·(v×w) = v·(w×u) = w·(u×v)! -/
theorem vec3_scalar_triple_product_cyclic (u v w : V3) :
    vdot u (vcross v w) = vdot v (vcross w u) ∧
    vdot v (vcross w u) = vdot w (vcross u v) := by
  cases u with | mk ux uy uz => cases v with | mk vx vy vz => cases w with | mk wx wy wz =>
    simp only [vdot, vcross]; constructor <;> grind

/-- Theorem 3: Universal 6-variable Lagrange norm identity ‖u × v‖^2 + (u · v)^2 = ‖u‖^2 ‖v‖^2! -/
theorem vec3_lagrange_cross_dot_pythagoras (u v : V3) :
    vdot (vcross u v) (vcross u v) + vdot u v * vdot u v = vdot u u * vdot v v := by
  cases u with | mk ux uy uz => cases v with | mk vx vy vz =>
    simp only [vdot, vcross]; grind

end D4DiscreteDiscrete4DVector3DScalarTripleAndLagrangeJacobiBridge
