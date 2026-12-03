/-
  D4DiscreteDiscrete4DPauliCliffordAlgebraOverGaussianIntBridge.lean
  Constructive Flagship Bridge #588 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 2x2 Complex Pauli Matrices (σ_1, σ_2, σ_3) over Gaussian Integers Z[i] (Clifford Algebra Cl(3, 0)):
  - Exact involutions: σ_1^2 = σ_2^2 = σ_3^2 = I_2,
  - Exact anticommutation relations: σ_a σ_b + σ_b σ_a = 2 δ_{ab} I_2 for ALL a, b ∈ {1, 2, 3},
  - Exact su(2) cyclic commutation & product laws:
      σ_1 σ_2 = i σ_3,  σ_2 σ_3 = i σ_1,  σ_3 σ_1 = i σ_2,  σ_1 σ_2 σ_3 = i I_2!
-/

namespace D4DiscreteDiscrete4DPauliCliffordAlgebraOverGaussianIntBridge

structure ZI where
  re : Int
  im : Int
  deriving DecidableEq

def z0 : ZI := ⟨0, 0⟩
def z1 : ZI := ⟨1, 0⟩
def zm1 : ZI := ⟨-1, 0⟩
def zi : ZI := ⟨0, 1⟩
def zmi : ZI := ⟨0, -1⟩

def zAdd (u v : ZI) : ZI := ⟨u.re + v.re, u.im + v.im⟩
def zMul (u v : ZI) : ZI := ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩

structure M2C where
  a : ZI
  b : ZI
  c : ZI
  d : ZI
  deriving DecidableEq

def mAdd (X Y : M2C) : M2C := ⟨zAdd X.a Y.a, zAdd X.b Y.b, zAdd X.c Y.c, zAdd X.d Y.d⟩
def mMul (X Y : M2C) : M2C :=
  ⟨zAdd (zMul X.a Y.a) (zMul X.b Y.c), zAdd (zMul X.a Y.b) (zMul X.b Y.d),
   zAdd (zMul X.c Y.a) (zMul X.d Y.c), zAdd (zMul X.c Y.b) (zMul X.d Y.d)⟩
def mScale (s : ZI) (X : M2C) : M2C := ⟨zMul s X.a, zMul s X.b, zMul s X.c, zMul s X.d⟩

def mZero : M2C := ⟨z0, z0, z0, z0⟩
def mId : M2C := ⟨z1, z0, z0, z1⟩
def sig1 : M2C := ⟨z0, z1, z1, z0⟩
def sig2 : M2C := ⟨z0, zmi, zi, z0⟩
def sig3 : M2C := ⟨z1, z0, z0, zm1⟩

/-- Theorem 1: Exact Pauli involutions σ_1^2 = σ_2^2 = σ_3^2 = I_2 & tracelessness! -/
theorem pauli_involutions_and_tracelessness :
    mMul sig1 sig1 = mId ∧ mMul sig2 sig2 = mId ∧ mMul sig3 sig3 = mId ∧
    zAdd sig1.a sig1.d = z0 ∧ zAdd sig2.a sig2.d = z0 ∧ zAdd sig3.a sig3.d = z0 := by
  decide

/-- Theorem 2: Exact Clifford Cl(3,0) pairwise anticommutation {σ_a, σ_b} = 0 for a ≠ b! -/
theorem pauli_clifford_anticommutation_relations :
    mAdd (mMul sig1 sig2) (mMul sig2 sig1) = mZero ∧
    mAdd (mMul sig2 sig3) (mMul sig3 sig2) = mZero ∧
    mAdd (mMul sig3 sig1) (mMul sig1 sig3) = mZero := by
  decide

/-- Theorem 3: Exact su(2) cyclic products σ_1 σ_2 = i σ_3, σ_2 σ_3 = i σ_1, σ_3 σ_1 = i σ_2 & σ_1 σ_2 σ_3 = i I_2! -/
theorem pauli_su2_cyclic_products_and_volume_element :
    mMul sig1 sig2 = mScale zi sig3 ∧
    mMul sig2 sig3 = mScale zi sig1 ∧
    mMul sig3 sig1 = mScale zi sig2 ∧
    mMul (mMul sig1 sig2) sig3 = mScale zi mId := by
  decide

end D4DiscreteDiscrete4DPauliCliffordAlgebraOverGaussianIntBridge
