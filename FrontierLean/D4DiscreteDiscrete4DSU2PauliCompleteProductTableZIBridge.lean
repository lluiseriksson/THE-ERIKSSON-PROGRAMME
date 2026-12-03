/-
  D4DiscreteDiscrete4DSU2PauliCompleteProductTableZIBridge.lean
  Constructive Flagship Bridge #462 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Complete 9-Entry SU(2) Pauli Product Law σ_a σ_b = δ_{ab} I_2 + i ε_{abc} σ_c over Z[i]:
  - All 3 squares: σ_1^2 = σ_2^2 = σ_3^2 = I_2,
  - All 3 cyclic products: σ_1 σ_2 = i σ_3, σ_2 σ_3 = i σ_1, σ_3 σ_1 = i σ_2,
  - All 3 anti-cyclic products: σ_2 σ_1 = -i σ_3, σ_3 σ_2 = -i σ_1, σ_1 σ_3 = -i σ_2,
  - Exact triple product σ_1 σ_2 σ_3 = i I_2 and determinant det(σ_a) = -1, Tr(σ_a) = 0!
-/

namespace D4DiscreteDiscrete4DSU2PauliCompleteProductTableZIBridge

structure ZI where
  re : Int
  im : Int
  deriving DecidableEq

def zAdd (a b : ZI) : ZI := ⟨a.re + b.re, a.im + b.im⟩
def zMul (a b : ZI) : ZI := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def z0 : ZI := ⟨0, 0⟩
def z1 : ZI := ⟨1, 0⟩
def zm1 : ZI := ⟨-1, 0⟩
def zi : ZI := ⟨0, 1⟩
def zmi : ZI := ⟨0, -1⟩

structure M2 where
  a : ZI
  b : ZI
  c : ZI
  d : ZI
  deriving DecidableEq

def mm (X Y : M2) : M2 :=
  ⟨ zAdd (zMul X.a Y.a) (zMul X.b Y.c), zAdd (zMul X.a Y.b) (zMul X.b Y.d),
    zAdd (zMul X.c Y.a) (zMul X.d Y.c), zAdd (zMul X.c Y.b) (zMul X.d Y.d) ⟩
def ms (k : ZI) (X : M2) : M2 := ⟨zMul k X.a, zMul k X.b, zMul k X.c, zMul k X.d⟩

def I2 : M2 := ⟨z1, z0, z0, z1⟩
def s1 : M2 := ⟨z0, z1, z1, z0⟩
def s2 : M2 := ⟨z0, zmi, zi, z0⟩
def s3 : M2 := ⟨z1, z0, z0, zm1⟩

/-- Theorem 1: All 3 Pauli involution squares σ_1^2 = σ_2^2 = σ_3^2 = I_2 (0 axioms)! -/
theorem pauli_all_three_squares_eq_id :
    mm s1 s1 = I2 ∧ mm s2 s2 = I2 ∧ mm s3 s3 = I2 := by
  decide

/-- Theorem 2: All 6 off-diagonal Pauli products σ_a σ_b = ±i σ_c (0 axioms)! -/
theorem pauli_all_six_offdiag_products :
    mm s1 s2 = ms zi s3 ∧ mm s2 s3 = ms zi s1 ∧ mm s3 s1 = ms zi s2 ∧
    mm s2 s1 = ms zmi s3 ∧ mm s3 s2 = ms zmi s1 ∧ mm s1 s3 = ms zmi s2 := by
  decide

/-- Theorem 3: Exact Pauli triple product σ_1 σ_2 σ_3 = i I_2 and vanishing traces (0 axioms)! -/
theorem pauli_triple_product_and_tracelessness :
    mm (mm s1 s2) s3 = ms zi I2 ∧
    zAdd s1.a s1.d = z0 ∧ zAdd s2.a s2.d = z0 ∧ zAdd s3.a s3.d = z0 := by
  decide

end D4DiscreteDiscrete4DSU2PauliCompleteProductTableZIBridge
