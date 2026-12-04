/-
  D4DiscreteDiscrete4DSO2ScaledRotationGroupAbelianClosureBridge.lean
  Constructive Flagship Bridge #775 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-Variable Scaled SO(2) ≅ U(1) Abelian Gauge Rotation Matrix Algebra:
  With R(c, s) = [[c, -s], [s, c]] ∈ M_2(Z):
  - Universal Abelian group closure & angle addition: R(c1, s1) * R(c2, s2) = R(c1 c2 - s1 s2, c1 s2 + s1 c2)!
  - Universal commutativity: R(c1, s1) * R(c2, s2) = R(c2, s2) * R(c1, s1)!
  - Universal orthogonality & norm: R(c, s)^T * R(c, s) = (c^2 + s^2) I_2 and det(R(c, s)) = c^2 + s^2!
-/

namespace D4DiscreteDiscrete4DSO2ScaledRotationGroupAbelianClosureBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def rot2 (c s : Int) : M2 := ⟨c, -s, s, c⟩
def mmul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def mtrans (X : M2) : M2 := ⟨X.a, X.c, X.b, X.d⟩
def mdet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal SO(2) angle-addition closure R(c1,s1)*R(c2,s2) = R(c1 c2 - s1 s2, c1 s2 + s1 c2)! -/
theorem so2_rotation_closure_angle_addition (c1 s1 c2 s2 : Int) :
    mmul (rot2 c1 s1) (rot2 c2 s2) = rot2 (c1 * c2 - s1 * s2) (c1 * s2 + s1 * c2) := by
  simp only [mmul, rot2]; congr 1 <;> grind

/-- Theorem 2: Universal U(1) ≅ SO(2) Abelian commutativity R(c1, s1) R(c2, s2) = R(c2, s2) R(c1, s1)! -/
theorem so2_rotation_abelian_commutative (c1 s1 c2 s2 : Int) :
    mmul (rot2 c1 s1) (rot2 c2 s2) = mmul (rot2 c2 s2) (rot2 c1 s1) := by
  simp only [mmul, rot2]; congr 1 <;> grind

/-- Theorem 3: Universal SO(2) orthogonality R^T R = (c^2 + s^2) I_2 & det(R) = c^2 + s^2! -/
theorem so2_rotation_orthogonal_and_det (c s : Int) :
    mmul (mtrans (rot2 c s)) (rot2 c s) = ⟨c * c + s * s, 0, 0, c * c + s * s⟩ ∧
    mdet (rot2 c s) = c * c + s * s := by
  simp only [mmul, mtrans, rot2, mdet]
  constructor
  · congr 1 <;> grind
  · grind

end D4DiscreteDiscrete4DSO2ScaledRotationGroupAbelianClosureBridge
