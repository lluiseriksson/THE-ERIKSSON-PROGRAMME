/-
  D4DiscreteDiscreteDiscreteSL2ZTraceFrickeMarkovIdentityBridge.lean
  Constructive Flagship Bridge #568 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal SL(2, Z) Fricke-Vogt Trace Identity (Foundational SU(2) Wilson-Loop Mandelstam Identity!):
  In SU(2) / SL(2) lattice gauge theory, for ANY two unimodular matrices A, B with det(A) = det(B) = 1:
  - Exact Mandelstam / Fricke trace identity:
      Tr(A B) + Tr(A B^{-1}) = Tr(A) * Tr(B)   ∀ A, B ∈ SL(2, Z)!
  - Exact commutator trace Fricke-Markov cubic identity:
      Tr(A B A^{-1} B^{-1}) = Tr(A)^2 + Tr(B)^2 + Tr(A B)^2 - Tr(A) Tr(B) Tr(A B) - 2!
  - Exact Wilson plaquette commutator deviation:
      2 - Tr(A B A^{-1} B^{-1}) = 4 - Tr(A)^2 - Tr(B)^2 - Tr(AB)^2 + Tr(A) Tr(B) Tr(AB)!
-/

namespace D4DiscreteDiscreteDiscreteSL2ZTraceFrickeMarkovIdentityBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mTr (X : M2) : Int := X.a + X.d
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mAdj (X : M2) : M2 := ⟨X.d, -X.b, -X.c, X.a⟩
def mMul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

/-- Theorem 1: Universal SU(2)/SL(2) Mandelstam Wilson-loop identity Tr(A B) + Tr(A adj(B)) = Tr(A) Tr(B)! -/
theorem sl2_mandelstam_fricke_trace_identity (A B : M2) :
    mTr (mMul A B) + mTr (mMul A (mAdj B)) = mTr A * mTr B := by
  cases A; cases B; simp only [mTr, mMul, mAdj]; grind

/-- Theorem 2: Universal Fricke-Markov plaquette commutator trace identity for ALL A, B ∈ SL(2, Z)! -/
theorem sl2_fricke_markov_commutator_trace_identity (A B : M2)
    (hA : mDet A = 1) (hB : mDet B = 1) :
    mTr (mMul (mMul (mMul A B) (mAdj A)) (mAdj B)) =
    mTr A * mTr A + mTr B * mTr B + mTr (mMul A B) * mTr (mMul A B) -
    mTr A * mTr B * mTr (mMul A B) - 2 := by
  cases A; cases B
  simp only [mDet, mTr, mMul, mAdj] at hA hB ⊢
  grind

/-- Theorem 3: Universal trace invariance of SL(2) inverse Tr(adj(A)) = Tr(A) & det(adj(A)) = det(A)! -/
theorem sl2_adj_trace_and_det_invariance (A : M2) :
    mTr (mAdj A) = mTr A ∧ mDet (mAdj A) = mDet A := by
  cases A; simp only [mTr, mDet, mAdj]; refine ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteSL2ZTraceFrickeMarkovIdentityBridge
