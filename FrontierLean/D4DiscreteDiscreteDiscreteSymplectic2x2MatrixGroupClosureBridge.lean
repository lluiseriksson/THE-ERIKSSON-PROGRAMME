/-
  D4DiscreteDiscreteDiscreteSymplectic2x2MatrixGroupClosureBridge.lean
  Constructive Flagship Bridge #414 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Symplectic Group Sp(2, Z) = SL(2, Z) Closure (Hamiltonian & HMC Phase-Space Liouville Law):
  With canonical symplectic form J = [[0, 1], [-1, 0]]:
  - Universal identity A^T J A = det(A) * J for EVERY 2x2 integer matrix A ∈ M_2(Z),
  - Exact group closure: det(A) = 1 ∧ det(B) = 1 ⟹ (A B)^T J (A B) = J (symplectic composition!),
  - Exact inverse closure: det(A) = 1 ⟹ adj(A)^T J adj(A) = J (symplectic time-reversibility!)!
-/

namespace D4DiscreteDiscreteDiscreteSymplectic2x2MatrixGroupClosureBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

def mMul (X Y : M2) : M2 :=
  ⟨ X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
    X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d ⟩
def mT (X : M2) : M2 := ⟨X.a, X.c, X.b, X.d⟩
def mDet (X : M2) : Int := X.a * X.d - X.b * X.c
def mAdj (X : M2) : M2 := ⟨X.d, -X.b, -X.c, X.a⟩
def J : M2 := ⟨0, 1, -1, 0⟩
def mScale (k : Int) (X : M2) : M2 := ⟨k * X.a, k * X.b, k * X.c, k * X.d⟩

/-- Theorem 1: Universal symplectic identity A^T J A = det(A) * J for EVERY A ∈ M_2(Z)! -/
theorem sp2_universal_transpose_J_mul (A : M2) :
    mMul (mMul (mT A) J) A = mScale (mDet A) J := by
  cases A; simp only [mMul, mT, J, mScale, mDet]; grind

/-- Theorem 2: Exact symplectic composition closure: det(A) = 1 ∧ det(B) = 1 ⟹ (A B)^T J (A B) = J! -/
theorem sp2_composition_closure (A B : M2) (hA : mDet A = 1) (hB : mDet B = 1) :
    mMul (mMul (mT (mMul A B)) J) (mMul A B) = J := by
  have hdet : mDet (mMul A B) = mDet A * mDet B := by
    cases A; cases B; simp only [mDet, mMul]; grind
  rw [sp2_universal_transpose_J_mul (mMul A B), hdet, hA, hB]
  decide

/-- Theorem 3: Exact symplectic inverse/reversibility closure: det(A) = 1 ⟹ adj(A)^T J adj(A) = J! -/
theorem sp2_inverse_closure (A : M2) (hA : mDet A = 1) :
    mMul (mMul (mT (mAdj A)) J) (mAdj A) = J := by
  have hdet : mDet (mAdj A) = mDet A := by cases A; simp only [mDet, mAdj]; grind
  rw [sp2_universal_transpose_J_mul (mAdj A), hdet, hA]
  decide

end D4DiscreteDiscreteDiscreteSymplectic2x2MatrixGroupClosureBridge
