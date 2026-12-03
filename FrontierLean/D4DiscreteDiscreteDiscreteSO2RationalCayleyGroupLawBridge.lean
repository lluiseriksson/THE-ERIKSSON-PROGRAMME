/-
  D4DiscreteDiscreteDiscreteSO2RationalCayleyGroupLawBridge.lean
  Constructive Flagship Bridge #573 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Rational SO(2) / U(1) Cayley-Weierstrass Group Law (Constructive Abelian Gauge Links):
  With rational rotation matrix R(t) = (1/(1+t^2)) [[1-t^2, -2t], [2t, 1-t^2]]
  represented homogeneously as H(p, q) = [[q^2 - p^2, -2 p q], [2 p q, q^2 - p^2]] with norm (q^2 + p^2)^2:
  - Exact orthogonality: H(p, q)^T * H(p, q) = (q^2 + p^2)^2 * I_2  ∀ p, q ∈ Z!
  - Exact tangent-addition group homomorphism:
      H(p1, q1) * H(p2, q2) = H(p1 * q2 + q1 * p2, q1 * q2 - p1 * p2)  ∀ p1, q1, p2, q2 ∈ Z!
  - Exact determinant law: det(H(p, q)) = (q^2 + p^2)^2 ≥ 0 (strictly proper SO(2))!
-/

namespace D4DiscreteDiscreteDiscreteSO2RationalCayleyGroupLawBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def hRot (p q : Int) : M2 := ⟨q * q - p * p, -(2 * p * q), 2 * p * q, q * q - p * p⟩
def mTrans (X : M2) : M2 := ⟨X.a, X.c, X.b, X.d⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Theorem 1: Universal rational SO(2) orthogonality H(p, q)^T * H(p, q) = (q^2 + p^2)^2 * I_2! -/
theorem so2_rational_cayley_orthogonality (p q : Int) :
    let s := (q * q + p * p) * (q * q + p * p)
    mMul (mTrans (hRot p q)) (hRot p q) = ⟨s, 0, 0, s⟩ ∧
    mDet (hRot p q) = s := by
  simp only [mMul, mTrans, hRot, mDet]; refine ⟨by congr 1 <;> grind, by grind⟩

/-- Theorem 2: Universal SO(2) tangent-addition group homomorphism H(p1,q1)*H(p2,q2) = H(p1q2+q1p2, q1q2-p1p2)! -/
theorem so2_rational_cayley_group_homomorphism (p1 q1 p2 q2 : Int) :
    mMul (hRot p1 q1) (hRot p2 q2) = hRot (p1 * q2 + q1 * p2) (q1 * q2 - p1 * p2) := by
  simp only [mMul, hRot]; congr 1 <;> grind

/-- Theorem 3: Universal SO(2) commutativity H(p1, q1) * H(p2, q2) = H(p2, q2) * H(p1, q1)! -/
theorem so2_rational_cayley_abelian_commutativity (p1 q1 p2 q2 : Int) :
    mMul (hRot p1 q1) (hRot p2 q2) = mMul (hRot p2 q2) (hRot p1 q1) := by
  simp only [mMul, hRot]; congr 1 <;> grind

end D4DiscreteDiscreteDiscreteSO2RationalCayleyGroupLawBridge
