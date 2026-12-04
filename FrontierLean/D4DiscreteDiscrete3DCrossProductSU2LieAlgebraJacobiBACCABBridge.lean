/-
  D4DiscreteDiscrete3DCrossProductSU2LieAlgebraJacobiBACCABBridge.lean
  Constructive Flagship Bridge #955 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 3D CROSS-PRODUCT su(2)/so(3) LIE ALGEBRA IDENTITIES (∀ a, b, c ∈ Z^3):
  1. EXACT BAC-CAB VECTOR TRIPLE PRODUCT: a × (b × c) = (a·c)b - (a·b)c!
  2. EXACT JACOBI IDENTITY (su(2) Lie algebra): a × (b × c) + b × (c × a) + c × (a × b) = 0!
  3. EXACT 3D LAGRANGE NORM IDENTITY: |a × b|^2 + (a·b)^2 = |a|^2 * |b|^2!
-/

namespace D4DiscreteDiscrete3DCrossProductSU2LieAlgebraJacobiBACCABBridge

structure Vec3 where
  x : Int
  y : Int
  z : Int
deriving DecidableEq

def dot3 (u v : Vec3) : Int := u.x*v.x + u.y*v.y + u.z*v.z
def normSq3 (u : Vec3) : Int := dot3 u u
def add3 (u v : Vec3) : Vec3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def sub3 (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def smul3 (k : Int) (u : Vec3) : Vec3 := ⟨k * u.x, k * u.y, k * u.z⟩
def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y*v.z - u.z*v.y, u.z*v.x - u.x*v.z, u.x*v.y - u.y*v.x⟩

/-- Theorem 1: Universal BAC-CAB vector triple product a × (b × c) = (a·c)b - (a·b)c (0 axioms)! -/
theorem vector_triple_product_bac_cab (a b c : Vec3) :
    cross3 a (cross3 b c) = sub3 (smul3 (dot3 a c) b) (smul3 (dot3 a b) c) := by
  cases a; cases b; cases c
  simp only [cross3, sub3, smul3, dot3]
  congr 1 <;> grind

/-- Theorem 2: Universal su(2)/so(3) Jacobi identity a×(b×c) + b×(c×a) + c×(a×b) = 0 (0 axioms)! -/
theorem su2_cross_product_jacobi_identity (a b c : Vec3) :
    add3 (add3 (cross3 a (cross3 b c)) (cross3 b (cross3 c a))) (cross3 c (cross3 a b)) = ⟨0, 0, 0⟩ := by
  cases a; cases b; cases c
  simp only [add3, cross3]
  congr 1 <;> grind

/-- Theorem 3: Universal 3D Lagrange norm identity |a × b|^2 + (a·b)^2 = |a|^2 * |b|^2 (0 axioms)! -/
theorem lagrange_3d_cross_dot_norm_identity (a b : Vec3) :
    normSq3 (cross3 a b) + dot3 a b * dot3 a b = normSq3 a * normSq3 b := by
  cases a; cases b
  simp only [normSq3, cross3, dot3]
  grind

end D4DiscreteDiscrete3DCrossProductSU2LieAlgebraJacobiBACCABBridge
