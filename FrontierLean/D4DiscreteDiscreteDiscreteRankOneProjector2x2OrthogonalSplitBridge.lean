/-
  D4DiscreteDiscreteDiscreteRankOneProjector2x2OrthogonalSplitBridge.lean
  Constructive Flagship Bridge #633 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 2x2 Rank-1 Orthogonal Projector & Complementary Spectral Resolution of Identity:
  For ANY 2D vector u = (a, b) ∈ Z^2 with squared norm N = a^2 + b^2:
      P(u) = [[a^2, a b], [a b, b^2]],   Q(u) = N * I_2 - P(u) = [[b^2, -a b], [-a b, a^2]]
  - Exact scaled idempotence:   P(u)^2 = N * P(u)  and  Q(u)^2 = N * Q(u)!
  - Exact orthogonality:        P(u) * Q(u) = Q(u) * P(u) = 0 (all 4 entries universally!)!
  - Exact spectral resolution:  P(u) + Q(u) = N * I_2,  det(P(u)) = det(Q(u)) = 0,  Tr(P) = Tr(Q) = N!
-/

namespace D4DiscreteDiscreteDiscreteRankOneProjector2x2OrthogonalSplitBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mZero : M2 := ⟨0, 0, 0, 0⟩
def mAdd (X Y : M2) : M2 := ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩
def mScale (s : Int) (X : M2) : M2 := ⟨s * X.a, s * X.b, s * X.c, s * X.d⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mTr (X : M2) : Int := X.a + X.d
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def projP (a b : Int) : M2 := ⟨a * a, a * b, a * b, b * b⟩
def projQ (a b : Int) : M2 := ⟨b * b, -(a * b), -(a * b), a * a⟩

/-- Theorem 1: Universal scaled idempotence P^2 = (a^2+b^2) P & Q^2 = (a^2+b^2) Q ∀ a, b ∈ Z! -/
theorem rank1_projectors_scaled_idempotent (a b : Int) :
    let n := a * a + b * b
    mMul (projP a b) (projP a b) = mScale n (projP a b) ∧
    mMul (projQ a b) (projQ a b) = mScale n (projQ a b) := by
  simp only [mMul, projP, projQ, mScale]; refine ⟨by congr 1 <;> grind, by congr 1 <;> grind⟩

/-- Theorem 2: Universal mutual orthogonality P * Q = Q * P = 0 ∀ a, b ∈ Z! -/
theorem rank1_projectors_mutually_orthogonal (a b : Int) :
    mMul (projP a b) (projQ a b) = mZero ∧
    mMul (projQ a b) (projP a b) = mZero := by
  simp only [mMul, projP, projQ, mZero]; refine ⟨by congr 1 <;> grind, by congr 1 <;> grind⟩

/-- Theorem 3: Universal resolution of identity P + Q = N I_2, zero det & trace = N ∀ a, b ∈ Z! -/
theorem rank1_projectors_resolution_of_identity (a b : Int) :
    let n := a * a + b * b
    mAdd (projP a b) (projQ a b) = ⟨n, 0, 0, n⟩ ∧
    mDet (projP a b) = 0 ∧ mDet (projQ a b) = 0 ∧
    mTr (projP a b) = n ∧ mTr (projQ a b) = n := by
  simp only [mAdd, projP, projQ, mDet, mTr]
  refine ⟨by congr 1 <;> grind, by grind, by grind, by grind, by grind⟩

end D4DiscreteDiscreteDiscreteRankOneProjector2x2OrthogonalSplitBridge
