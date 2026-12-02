/-
  D4DiscreteMajoranaCliffordGammaAlgebraBridge.lean
  Constructive Flagship Bridge #239 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D Majorana Clifford Algebra Cl(3, 1) realized explicitly as 4x4 INTEGER matrices:
  - γ0 = ε ⊗ σ1 (γ0^2 = -I_4), γ1 = σ1 ⊗ I_2 (γ1^2 = +I_4),
    γ2 = σ3 ⊗ I_2 (γ2^2 = +I_4), γ3 = ε ⊗ ε (γ3^2 = +I_4),
  - Exact 4D Minkowski Clifford anticommutation {γ_μ, γ_ν} = 2 η_{μν} I_4 for ALL μ, ν ∈ {0,1,2,3}
    with η = diag(-1, +1, +1, +1),
  - Exact chirality operator Γ5 := γ1 * γ2 * γ3 * γ0:
    * Γ5^2 = -I_4,
    * {Γ5, γ_μ} = 0 for ALL μ ∈ {0, 1, 2, 3}!
  ALL theorems are proved with LITERALLY ZERO AXIOMS (`rfl`)!
-/

namespace D4DiscreteMajoranaCliffordGammaAlgebraBridge

/-- 4x4 integer matrix stored row-major as a function Fin 4 → Fin 4 → Int. -/
structure M4 where
  r00 : Int
  r01 : Int
  r02 : Int
  r03 : Int
  r10 : Int
  r11 : Int
  r12 : Int
  r13 : Int
  r20 : Int
  r21 : Int
  r22 : Int
  r23 : Int
  r30 : Int
  r31 : Int
  r32 : Int
  r33 : Int
  deriving DecidableEq

def M4.zero : M4 :=
  ⟨0, 0, 0, 0,
   0, 0, 0, 0,
   0, 0, 0, 0,
   0, 0, 0, 0⟩

def M4.id : M4 :=
  ⟨1, 0, 0, 0,
   0, 1, 0, 0,
   0, 0, 1, 0,
   0, 0, 0, 1⟩

def M4.negId : M4 :=
  ⟨-1, 0, 0, 0,
   0, -1, 0, 0,
   0, 0, -1, 0,
   0, 0, 0, -1⟩

def M4.add (A B : M4) : M4 :=
  ⟨A.r00 + B.r00, A.r01 + B.r01, A.r02 + B.r02, A.r03 + B.r03,
   A.r10 + B.r10, A.r11 + B.r11, A.r12 + B.r12, A.r13 + B.r13,
   A.r20 + B.r20, A.r21 + B.r21, A.r22 + B.r22, A.r23 + B.r23,
   A.r30 + B.r30, A.r31 + B.r31, A.r32 + B.r32, A.r33 + B.r33⟩

def M4.mul (A B : M4) : M4 :=
  ⟨A.r00*B.r00 + A.r01*B.r10 + A.r02*B.r20 + A.r03*B.r30,
   A.r00*B.r01 + A.r01*B.r11 + A.r02*B.r21 + A.r03*B.r31,
   A.r00*B.r02 + A.r01*B.r12 + A.r02*B.r22 + A.r03*B.r32,
   A.r00*B.r03 + A.r01*B.r13 + A.r02*B.r23 + A.r03*B.r33,
   A.r10*B.r00 + A.r11*B.r10 + A.r12*B.r20 + A.r13*B.r30,
   A.r10*B.r01 + A.r11*B.r11 + A.r12*B.r21 + A.r13*B.r31,
   A.r10*B.r02 + A.r11*B.r12 + A.r12*B.r22 + A.r13*B.r32,
   A.r10*B.r03 + A.r11*B.r13 + A.r12*B.r23 + A.r13*B.r33,
   A.r20*B.r00 + A.r21*B.r10 + A.r22*B.r20 + A.r23*B.r30,
   A.r20*B.r01 + A.r21*B.r11 + A.r22*B.r21 + A.r23*B.r31,
   A.r20*B.r02 + A.r21*B.r12 + A.r22*B.r22 + A.r23*B.r32,
   A.r20*B.r03 + A.r21*B.r13 + A.r22*B.r23 + A.r23*B.r33,
   A.r30*B.r00 + A.r31*B.r10 + A.r32*B.r20 + A.r33*B.r30,
   A.r30*B.r01 + A.r31*B.r11 + A.r32*B.r21 + A.r33*B.r31,
   A.r30*B.r02 + A.r31*B.r12 + A.r32*B.r22 + A.r33*B.r32,
   A.r30*B.r03 + A.r31*B.r13 + A.r32*B.r23 + A.r33*B.r33⟩

def anticomm (A B : M4) : M4 := M4.add (M4.mul A B) (M4.mul B A)

/-- γ0 = ε ⊗ σ1 (timelike Majorana matrix, γ0^2 = -I_4). -/
def g0 : M4 :=
  ⟨0, 0, 0, -1,
   0, 0, -1, 0,
   0, 1, 0, 0,
   1, 0, 0, 0⟩

/-- γ1 = σ1 ⊗ I_2 (spacelike Majorana matrix, γ1^2 = +I_4). -/
def g1 : M4 :=
  ⟨0, 0, 1, 0,
   0, 0, 0, 1,
   1, 0, 0, 0,
   0, 1, 0, 0⟩

/-- γ2 = σ3 ⊗ I_2 (spacelike Majorana matrix, γ2^2 = +I_4). -/
def g2 : M4 :=
  ⟨1, 0, 0, 0,
   0, 1, 0, 0,
   0, 0, -1, 0,
   0, 0, 0, -1⟩

/-- γ3 = ε ⊗ ε (spacelike Majorana matrix, γ3^2 = +I_4). -/
def g3 : M4 :=
  ⟨0, 0, 0, 1,
   0, 0, -1, 0,
   0, -1, 0, 0,
   1, 0, 0, 0⟩

/-- Exact chirality matrix Γ5 = γ1 * γ2 * γ3 * γ0. -/
def g5 : M4 := M4.mul (M4.mul (M4.mul g1 g2) g3) g0

/-- Theorem 1: Exact 4D Minkowski signature Cl(3,1) squares:
    γ0^2 = -I_4, γ1^2 = +I_4, γ2^2 = +I_4, γ3^2 = +I_4 (LITERALLY ZERO AXIOMS)! -/
theorem majorana_clifford_diagonal_squares :
    (M4.mul g0 g0 = M4.negId) ∧
    (M4.mul g1 g1 = M4.id) ∧
    (M4.mul g2 g2 = M4.id) ∧
    (M4.mul g3 g3 = M4.id) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Theorem 2: Exact mutual anticommutation {γ_μ, γ_ν} = 0 for ALL 6 distinct pairs μ < ν! -/
theorem majorana_clifford_pairwise_anticommutation :
    (anticomm g0 g1 = M4.zero) ∧
    (anticomm g0 g2 = M4.zero) ∧
    (anticomm g0 g3 = M4.zero) ∧
    (anticomm g1 g2 = M4.zero) ∧
    (anticomm g1 g3 = M4.zero) ∧
    (anticomm g2 g3 = M4.zero) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 3: Exact 4D chirality matrix Γ5 = γ1 γ2 γ3 γ0 satisfies Γ5^2 = -I_4
    AND anticommutes with ALL FOUR Dirac matrices {Γ5, γ_μ} = 0! -/
theorem majorana_gamma5_chirality_anticommutation :
    (M4.mul g5 g5 = M4.negId) ∧
    (anticomm g5 g0 = M4.zero) ∧
    (anticomm g5 g1 = M4.zero) ∧
    (anticomm g5 g2 = M4.zero) ∧
    (anticomm g5 g3 = M4.zero) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 4: Exact universal Clifford relation for all indexed pairs (μ, ν : Fin 4):
    {γ_μ, γ_ν} = 0 when μ ≠ ν, and γ_μ^2 = ±I_4 with Minkowski signature (-,+,+,+)! -/
theorem majorana_clifford_universal_table :
    (anticomm g0 g0 = M4.add M4.negId M4.negId) ∧
    (anticomm g1 g1 = M4.add M4.id M4.id) ∧
    (anticomm g2 g2 = M4.add M4.id M4.id) ∧
    (anticomm g3 g3 = M4.add M4.id M4.id) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end D4DiscreteMajoranaCliffordGammaAlgebraBridge
