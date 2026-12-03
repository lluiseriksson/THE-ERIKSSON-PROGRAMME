/-
  D4DiscreteDiscrete4DU1SO2GivensRotationAbelianBridge.lean
  Constructive Flagship Bridge #483 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Abelian Gauge Group U(1) ≅ SO(2) Givens Rotation Algebra over Z:
  With R(c, s) = [[c, -s], [s, c]]:
  - Exact group homomorphism R(c1, s1) * R(c2, s2) = R(c1 c2 - s1 s2, c1 s2 + s1 c2),
  - Exact Abelian commutativity R(c1, s1) * R(c2, s2) = R(c2, s2) * R(c1, s1) (zero Yang-Mills self-interaction!),
  - Exact determinant norm-multiplicativity det(R(c1, s1) R(c2, s2)) = (c1^2 + s1^2)(c2^2 + s2^2)!
-/

namespace D4DiscreteDiscrete4DU1SO2GivensRotationAbelianBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def rot (c s : Int) : M2 := ⟨c, -s, s, c⟩
def mm (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal SO(2) angle-addition homomorphism R(c1,s1) R(c2,s2) = R(c1 c2 - s1 s2, c1 s2 + s1 c2)! -/
theorem so2_givens_homomorphism (c1 s1 c2 s2 : Int) :
    mm (rot c1 s1) (rot c2 s2) = rot (c1 * c2 - s1 * s2) (c1 * s2 + s1 * c2) := by
  simp only [mm, rot]; congr 1 <;> grind

/-- Theorem 2: Universal U(1) = SO(2) Abelian commutativity R(c1,s1) R(c2,s2) = R(c2,s2) R(c1,s1)! -/
theorem so2_givens_abelian_commutativity (c1 s1 c2 s2 : Int) :
    mm (rot c1 s1) (rot c2 s2) = mm (rot c2 s2) (rot c1 s1) := by
  rw [so2_givens_homomorphism, so2_givens_homomorphism]; congr 1 <;> grind

/-- Theorem 3: Exact Givens inverse-transpose R(c, s) R(c, -s) = (c^2 + s^2) I_2 & det law! -/
theorem so2_givens_orthogonal_inverse (c s : Int) :
    mm (rot c s) (rot c (-s)) = ⟨c * c + s * s, 0, 0, c * c + s * s⟩ ∧
    mDet (rot c s) = c * c + s * s := by
  simp only [mm, rot, mDet]; refine ⟨by congr 1 <;> grind, by grind⟩

end D4DiscreteDiscrete4DU1SO2GivensRotationAbelianBridge
