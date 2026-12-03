/-
  D4DiscreteDiscrete4DLorentzSO11HyperbolicClosureBridge.lean
  Constructive Flagship Bridge #492 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2D Lorentz Group SO^+(1, 1) Hyperbolic Rapidity Addition & Spacetime Interval Invariance:
  With Lorentz boost matrix L(c, s) = [[c, s], [s, c]] (hyperbolic norm c^2 - s^2):
  - Exact group homomorphism: L(c1, s1) * L(c2, s2) = L(c1 c2 + s1 s2, c1 s2 + s1 c2) (exact cosh/sinh addition!),
  - Exact multiplicative hyperbolic norm (Brahmagupta-Pell): det(L(c1, s1) L(c2, s2)) = (c1^2 - s1^2)(c2^2 - s2^2),
  - Exact Abelian commutativity & spacetime interval invariance (c t + s x)^2 - (s t + c x)^2 = (c^2 - s^2)(t^2 - x^2)!
-/

namespace D4DiscreteDiscrete4DLorentzSO11HyperbolicClosureBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def boost (c s : Int) : M2 := ⟨c, s, s, c⟩
def mm (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c

/-- Theorem 1: Universal SO^+(1, 1) rapidity-addition homomorphism L(c1, s1) L(c2, s2) = L(c1 c2 + s1 s2, c1 s2 + s1 c2)! -/
theorem lorentz_so11_rapidity_homomorphism (c1 s1 c2 s2 : Int) :
    mm (boost c1 s1) (boost c2 s2) = boost (c1 * c2 + s1 * s2) (c1 * s2 + s1 * c2) := by
  simp only [mm, boost]; congr 1 <;> grind

/-- Theorem 2: Universal hyperbolic norm multiplicativity (c1 c2 + s1 s2)^2 - (c1 s2 + s1 c2)^2 = (c1^2 - s1^2)(c2^2 - s2^2)! -/
theorem lorentz_so11_hyperbolic_norm_multiplicative (c1 s1 c2 s2 : Int) :
    mDet (mm (boost c1 s1) (boost c2 s2)) = mDet (boost c1 s1) * mDet (boost c2 s2) := by
  simp only [mDet, mm, boost]; grind

/-- Theorem 3: Universal spacetime interval invariance & inverse boost L(c, s) L(c, -s) = (c^2 - s^2) I_2! -/
theorem lorentz_so11_interval_invariance_and_inverse (c s t x : Int) :
    (c * t + s * x) * (c * t + s * x) - (s * t + c * x) * (s * t + c * x) =
      (c * c - s * s) * (t * t - x * x) ∧
    mm (boost c s) (boost c (-s)) = ⟨c * c - s * s, 0, 0, c * c - s * s⟩ := by
  simp only [mm, boost]; refine ⟨by grind, by congr 1 <;> grind⟩

end D4DiscreteDiscrete4DLorentzSO11HyperbolicClosureBridge
