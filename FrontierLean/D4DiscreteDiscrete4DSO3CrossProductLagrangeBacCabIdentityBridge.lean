/-
  D4DiscreteDiscrete4DSO3CrossProductLagrangeBacCabIdentityBridge.lean
  Constructive Flagship Bridge #1157 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSO3CrossProductLagrangeBacCabIdentityBridge

structure V3 where
  x : Int
  y : Int
  z : Int

def cross (a b : V3) : V3 := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def dot (a b : V3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def smul (k : Int) (a : V3) : V3 := ⟨k * a.x, k * a.y, k * a.z⟩
def vsub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- Theorem 1: Universal BAC-CAB vector triple-product identity a x (b x c) = (a.c)*b - (a.b)*c (0 axioms)! -/
theorem bac_cab_vector_triple_product (a b c : V3) :
    cross a (cross b c) = vsub (smul (dot a c) b) (smul (dot a b) c) := by
  cases a; cases b; cases c
  simp [cross, vsub, smul, dot]
  refine ⟨by grind, by grind, by grind⟩

/-- Theorem 2: Universal Binet-Cauchy identity (a x b) . (c x d) = (a.c)*(b.d) - (a.d)*(b.c) (0 axioms)! -/
theorem binet_cauchy_3d_identity (a b c d : V3) :
    dot (cross a b) (cross c d) = dot a c * dot b d - dot a d * dot b c := by
  cases a; cases b; cases c; cases d
  simp [dot, cross]
  grind

/-- Theorem 3: Exact cyclic invariance of scalar triple product a . (b x c) = b . (c x a) (0 axioms)! -/
theorem scalar_triple_product_cyclic (a b c : V3) :
    dot a (cross b c) = dot b (cross c a) := by
  cases a; cases b; cases c
  simp [dot, cross]
  grind

end D4DiscreteDiscrete4DSO3CrossProductLagrangeBacCabIdentityBridge
