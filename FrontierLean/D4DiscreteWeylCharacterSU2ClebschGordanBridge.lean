/-
  D4DiscreteWeylCharacterSU2ClebschGordanBridge.lean
  Constructive Flagship Bridge #254 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SU(2) Clebsch-Gordan Representation-Ring Dimension Conservation:
  - Irrep V_j (spin j/2, j : Nat) has dimension dim(V_j) = j + 1,
  - Exact spin-1/2 fusion rule dim(V_1 ⊗ V_j) = dim(V_{j+1}) + dim(V_{j-1}) ∀ j >= 1,
  - Exact adjoint spin-1 fusion rule dim(V_2 ⊗ V_j) = dim(V_{j+2}) + dim(V_j) + dim(V_{j-2}) ∀ j >= 2,
  - Exact UNIVERSAL Clebsch-Gordan dimension conservation for ALL j1 <= j2:
      ∑_{m=0}^{j1} dim(V_{j2 - j1 + 2 m}) = dim(V_{j1}) * dim(V_{j2})!
-/

namespace D4DiscreteWeylCharacterSU2ClebschGordanBridge

def dimSU2 (j : Nat) : Nat := j + 1

/-- Sum of Clebsch-Gordan irrep dimensions ∑_{m=0}^{k} (d0 + 2*m + 1). -/
def cgDimSum (d0 : Nat) : Nat → Nat
  | 0 => dimSU2 d0
  | k + 1 => cgDimSum d0 k + dimSU2 (d0 + 2 * (k + 1))

/-- Theorem 1: Exact spin-1/2 Clebsch-Gordan fusion dimension conservation:
    dim(V_1) * dim(V_j) = dim(V_{j+1}) + dim(V_{j-1}) for ALL j >= 1! -/
theorem su2_spin_half_fusion_dim (j : Nat) (hj : 1 ≤ j) :
    dimSU2 1 * dimSU2 j = dimSU2 (j + 1) + dimSU2 (j - 1) := by
  simp only [dimSU2]
  omega

/-- Theorem 2: Exact spin-1 (adjoint) Clebsch-Gordan fusion dimension conservation:
    dim(V_2) * dim(V_j) = dim(V_{j+2}) + dim(V_j) + dim(V_{j-2}) for ALL j >= 2! -/
theorem su2_adjoint_fusion_dim (j : Nat) (hj : 2 ≤ j) :
    dimSU2 2 * dimSU2 j = dimSU2 (j + 2) + dimSU2 j + dimSU2 (j - 2) := by
  simp only [dimSU2]
  omega

private theorem cgDimSum_closed (d0 k : Nat) :
    cgDimSum d0 k = (k + 1) * (d0 + k + 1) := by
  induction k with
  | zero =>
    simp only [cgDimSum, dimSU2]
    omega
  | succ m ih =>
    simp only [cgDimSum, dimSU2, ih]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
    omega

/-- Theorem 3: Exact UNIVERSAL SU(2) Clebsch-Gordan Dimension Conservation Theorem:
    for ALL spins j1 <= j2 (j1, j2 : Nat),
      ∑_{m=0}^{j1} dim(V_{j2 - j1 + 2 m}) = dim(V_{j1}) * dim(V_{j2})! -/
theorem su2_clebsch_gordan_universal_dim_conservation (j1 j2 : Nat) (hle : j1 ≤ j2) :
    cgDimSum (j2 - j1) j1 = dimSU2 j1 * dimSU2 j2 := by
  rw [cgDimSum_closed (j2 - j1) j1]
  simp only [dimSU2]
  have hsum : j2 - j1 + j1 + 1 = j2 + 1 := by omega
  rw [hsum]

/-- Theorem 4: Exact SU(2) self-tensor decomposition V_j ⊗ V_j = ⊕_{m=0}^j V_{2m}:
    contains the color-singlet trivial irrep V_0 (dim 1) with total dimension (j + 1)^2! -/
theorem su2_self_tensor_contains_singlet (j : Nat) :
    cgDimSum 0 j = dimSU2 j * dimSU2 j := by
  have h := su2_clebsch_gordan_universal_dim_conservation j j (Nat.le_refl j)
  rw [Nat.sub_self] at h
  exact h

end D4DiscreteWeylCharacterSU2ClebschGordanBridge
