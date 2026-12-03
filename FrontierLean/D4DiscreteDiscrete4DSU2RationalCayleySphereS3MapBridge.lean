/-
  D4DiscreteDiscrete4DSU2RationalCayleySphereS3MapBridge.lean
  Constructive Flagship Bridge #614 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Rational Stereographic / Cayley Parameterization of SU(2) ≅ S^3 from su(2) ≅ R^3:
  For ANY (s, x, y, z) ∈ Z^4 (Lie algebra tangent vector v = (x, y, z)/s ∈ su(2)):
      U(s, x, y, z) = (s^2 - (x^2 + y^2 + z^2), 2 s x, 2 s y, 2 s z) ∈ H(Z)
  - Exact S^3 sphere equation (4-square Pythagorean quadruple!):
      N(U(s, x, y, z)) = (s^2 + x^2 + y^2 + z^2)^2  ∀ s, x, y, z ∈ Z!
  - Exact inverse law: U(s, x, y, z) * U(s, -x, -y, -z) = ((s^2 + x^2 + y^2 + z^2)^2, 0, 0, 0)!
  - Exact Wilson-action small-field equivalence:
      (s^2 + r^2) - (s^2 - r^2) = 2 * (x^2 + y^2 + z^2)   [i.e. 1 - (1/2) Tr(U) = 2 r^2 / (s^2 + r^2)]!
-/

namespace D4DiscreteDiscrete4DSU2RationalCayleySphereS3MapBridge

structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int

def cayleyS3 (s x y z : Int) : Quat :=
  ⟨s * s - (x * x + y * y + z * z), 2 * s * x, 2 * s * y, 2 * s * z⟩

def qNorm (q : Quat) : Int := q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

def qMul (p q : Quat) : Quat :=
  { w := p.w * q.w - p.x * q.x - p.y * q.y - p.z * q.z
    x := p.w * q.x + p.x * q.w + p.y * q.z - p.z * q.y
    y := p.w * q.y - p.x * q.z + p.y * q.w + p.z * q.x
    z := p.w * q.z + p.x * q.y - p.y * q.x + p.z * q.w }

/-- Theorem 1: Universal rational S^3 4-square norm N(Cayley(s,x,y,z)) = (s^2+x^2+y^2+z^2)^2! -/
theorem su2_cayley_s3_exact_sphere_norm (s x y z : Int) :
    let d := s * s + x * x + y * y + z * z
    qNorm (cayleyS3 s x y z) = d * d := by
  simp only [qNorm, cayleyS3]; grind

/-- Theorem 2: Universal SU(2) Cayley inverse U(s,x,y,z) * U(s,-x,-y,-z) = (d^2, 0, 0, 0)! -/
theorem su2_cayley_s3_exact_inverse (s x y z : Int) :
    let d := s * s + x * x + y * y + z * z
    qMul (cayleyS3 s x y z) (cayleyS3 s (-x) (-y) (-z)) = ⟨d * d, 0, 0, 0⟩ := by
  simp only [qMul, cayleyS3]; congr 1 <;> grind

/-- Theorem 3: Exact SU(2) Wilson-action deviation d - U.w = 2 * ||v||^2 ∀ s, x, y, z ∈ Z! -/
theorem su2_cayley_wilson_action_deviation (s x y z : Int) :
    (s * s + x * x + y * y + z * z) - (cayleyS3 s x y z).w = 2 * (x * x + y * y + z * z) := by
  simp only [cayleyS3]; grind

end D4DiscreteDiscrete4DSU2RationalCayleySphereS3MapBridge
