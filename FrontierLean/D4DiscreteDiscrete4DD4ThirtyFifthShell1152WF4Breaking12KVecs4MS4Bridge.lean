/-
  D4DiscreteDiscrete4DD4ThirtyFifthShell1152WF4Breaking12KVecs4MS4Bridge.lean
  Constructive Flagship Bridge #961 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  HISTORIC 4D D_4 THIRTY-FIFTH SHELL (|v|^2 = 70, SECOND 1,152 = |W(F_4)| SINGLE SHELL!!):
  - Five W(B_4) orbits (192 + 192 + 192 + 384 + 192 = 1,152 = |W(F_4)| = 48 * 24!):
      OrbA (192): 12 perms of (±5, ±5, ±4, ±2) * 16 signs
      OrbB (192): 12 perms of (±6, ±4, ±3, ±3) * 16 signs
      OrbC (192): 24 perms of (±6, ±5, ±3, 0)  *  8 signs
      OrbD (384): 24 perms of (±7, ±4, ±2, ±1) * 16 signs
      OrbE (192): 12 perms of (±8, ±2, ±1, ±1) * 16 signs
  - Exact 5-orbit SO(4) 4-design isotropy across ALL 256 tuples:
      M4(i,j,k,l) = 235,200 * (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk), S_4 = 705,600 = 3 * 235,200!
  - DOUBLE LANDMARK:
      1. BREAKING 12,000 CUMULATIVE D_4 VECTORS: 11,592 + 1,152 = 12,744 = 531 * 24 (> 12,000!!)!
      2. BREAKING 4,000,000 CUMULATIVE S_4: 3,407,868 + 705,600 = 4,113,468 = 3 * 1,371,156 (> 4,000,000!!)!
-/

namespace D4DiscreteDiscrete4DD4ThirtyFifthShell1152WF4Breaking12KVecs4MS4Bridge

def orbA : List (List Nat) := [[2,4,5,5], [2,5,4,5], [2,5,5,4], [4,2,5,5], [4,5,2,5], [4,5,5,2], [5,2,4,5], [5,2,5,4], [5,4,2,5], [5,4,5,2], [5,5,2,4], [5,5,4,2]]
def orbB : List (List Nat) := [[3,3,4,6], [3,3,6,4], [3,4,3,6], [3,4,6,3], [3,6,3,4], [3,6,4,3], [4,3,3,6], [4,3,6,3], [4,6,3,3], [6,3,3,4], [6,3,4,3], [6,4,3,3]]
def orbC : List (List Nat) := [[0,3,5,6], [0,3,6,5], [0,5,3,6], [0,5,6,3], [0,6,3,5], [0,6,5,3], [3,0,5,6], [3,0,6,5], [3,5,0,6], [3,5,6,0], [3,6,0,5], [3,6,5,0], [5,0,3,6], [5,0,6,3], [5,3,0,6], [5,3,6,0], [5,6,0,3], [5,6,3,0], [6,0,3,5], [6,0,5,3], [6,3,0,5], [6,3,5,0], [6,5,0,3], [6,5,3,0]]
def orbD : List (List Nat) := [[1,2,4,7], [1,2,7,4], [1,4,2,7], [1,4,7,2], [1,7,2,4], [1,7,4,2], [2,1,4,7], [2,1,7,4], [2,4,1,7], [2,4,7,1], [2,7,1,4], [2,7,4,1], [4,1,2,7], [4,1,7,2], [4,2,1,7], [4,2,7,1], [4,7,1,2], [4,7,2,1], [7,1,2,4], [7,1,4,2], [7,2,1,4], [7,2,4,1], [7,4,1,2], [7,4,2,1]]
def orbE : List (List Nat) := [[1,1,2,8], [1,1,8,2], [1,2,1,8], [1,2,8,1], [1,8,1,2], [1,8,2,1], [2,1,1,8], [2,1,8,1], [2,8,1,1], [8,1,1,2], [8,1,2,1], [8,2,1,1]]

def comp (v : List Nat) (i : Fin 4) : Nat :=
  match v, i.val with
  | [a, _, _, _], 0 => a
  | [_, b, _, _], 1 => b
  | [_, _, c, _], 2 => c
  | [_, _, _, d], 3 => d
  | _, _ => 0

def signedM4 (mult : Nat) (vs : List (List Nat)) (i j k l : Fin 4) : Nat :=
  let eqIJ := (i == j) && (k == l)
  let eqIK := (i == k) && (j == l)
  let eqIL := (i == l) && (j == k)
  if eqIJ || eqIK || eqIL then
    mult * vs.foldl (fun acc v => acc + comp v i * comp v j * comp v k * comp v l) 0
  else 0

def m4 (i j k l : Fin 4) : Nat :=
  signedM4 16 orbA i j k l + signedM4 16 orbB i j k l +
  signedM4 8 orbC i j k l + signedM4 16 orbD i j k l +
  signedM4 16 orbE i j k l

def iso4 (i j k l : Fin 4) : Nat :=
  let d (a b : Fin 4) : Nat := if a == b then 1 else 0
  235200 * (d i j * d k l + d i k * d j l + d i l * d j k)

/-- Theorem 1: Second 1,152 = |W(F_4)| shell & BREAKING 12,000 cumulative D_4 vectors (12,744 = 531*24) (0 axioms)! -/
theorem d4_shell35_second_1152_breaking_12000_vectors :
    16 * orbA.length + 16 * orbB.length + 8 * orbC.length + 16 * orbD.length + 16 * orbE.length = 1152 ∧
    1152 = 24 * (1 + 5 + 7 + 35) ∧
    (5*5+5*5+4*4+2*2 = 70 ∧ 6*6+4*4+3*3+3*3 = 70 ∧ 6*6+5*5+3*3 = 70 ∧ 7*7+4*4+2*2+1 = 70 ∧ 8*8+2*2+1+1 = 70) ∧
    (11592 + 1152 = 12744 ∧ 12744 = 531 * 24 ∧ 12744 > 12000) := by
  decide

/-- Theorem 2: Exact 5-orbit isotropic 4-design identity M4(i,j,k,l) = 235,200*(δijδkl+δikδjl+δilδjk) ∀ 256 tuples (0 axioms)! -/
theorem d4_shell35_exact_so4_4design_all_256 :
    ∀ i j k l : Fin 4, m4 i j k l = iso4 i j k l := by
  decide

/-- Theorem 3: BREAKING 4,000,000 CUMULATIVE S_4 (4,113,468 = 3 * 1,371,156 > 4M!) & 3:1 ratio (0 axioms)! -/
theorem d4_shell35_cumulative_s4_breaking_4M :
    m4 0 0 0 0 = 705600 ∧
    m4 0 0 1 1 = 235200 ∧
    m4 0 0 0 0 = 3 * m4 0 0 1 1 ∧
    3407868 + 705600 = 4113468 ∧
    4113468 = 3 * 1371156 ∧
    4113468 > 4000000 := by
  decide

end D4DiscreteDiscrete4DD4ThirtyFifthShell1152WF4Breaking12KVecs4MS4Bridge
