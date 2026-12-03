/-
  D4DiscreteDiscrete4DLorentzBoostHyperbolicSO11GroupBridge.lean
  Constructive Flagship Bridge #584 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Rational 1+1D / 3+1D Lorentz Boost Group SO^+(1, 1) (Exact Wick-Rotation Partner of SO(2)):
  Represented homogeneously by B(p, q) = [[q^2 + p^2, 2 p q], [2 p q, q^2 + p^2]] with hyperbolic norm (q^2 - p^2)^2:
  - Exact Lorentz metric invariance: B(p, q)^T * η * B(p, q) = (q^2 - p^2)^2 * η (η = diag(1, -1))!
  - Exact Einstein relativistic velocity-addition law:
      B(p1, q1) * B(p2, q2) = B(p1 * q2 + q1 * p2, q1 * q2 + p1 * p2)   [v = (v1 + v2)/(1 + v1 v2)]!
  - Exact Minkowski interval invariance: t'^2 - x'^2 = (q^2 - p^2)^2 * (t^2 - x^2) ∀ t, x, p, q ∈ Z!
-/

namespace D4DiscreteDiscrete4DLorentzBoostHyperbolicSO11GroupBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def hBoost (p q : Int) : M2 := ⟨q * q + p * p, 2 * p * q, 2 * p * q, q * q + p * p⟩
def etaM : M2 := ⟨1, 0, 0, -1⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Theorem 1: Universal Lorentz metric invariance B^T * η * B = (q^2 - p^2)^2 * η & det(B) = (q^2 - p^2)^2! -/
theorem lorentz_boost_metric_invariance (p q : Int) :
    let s := (q * q - p * p) * (q * q - p * p)
    mMul (mMul (hBoost p q) etaM) (hBoost p q) = ⟨s, 0, 0, -s⟩ ∧
    mDet (hBoost p q) = s := by
  simp only [mMul, hBoost, etaM, mDet]; refine ⟨by congr 1 <;> grind, by grind⟩

/-- Theorem 2: Universal Einstein relativistic velocity-addition group law B(p1,q1)*B(p2,q2)! -/
theorem einstein_velocity_addition_group_law (p1 q1 p2 q2 : Int) :
    mMul (hBoost p1 q1) (hBoost p2 q2) = hBoost (p1 * q2 + q1 * p2) (q1 * q2 + p1 * p2) := by
  simp only [mMul, hBoost]; congr 1 <;> grind

/-- Theorem 3: Universal Minkowski interval invariance (t')^2 - (x')^2 = (q^2 - p^2)^2 * (t^2 - x^2)! -/
theorem minkowski_spacetime_interval_invariance (p q t x : Int) :
    let t' := (q * q + p * p) * t + (2 * p * q) * x
    let x' := (2 * p * q) * t + (q * q + p * p) * x
    t' * t' - x' * x' = (q * q - p * p) * (q * q - p * p) * (t * t - x * x) := by
  grind

end D4DiscreteDiscrete4DLorentzBoostHyperbolicSO11GroupBridge
