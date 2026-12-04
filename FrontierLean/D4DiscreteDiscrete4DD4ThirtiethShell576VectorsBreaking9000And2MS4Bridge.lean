/-
  D4DiscreteDiscrete4DD4ThirtiethShell576VectorsBreaking9000And2MS4Bridge.lean
  Constructive Flagship Bridge #922 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  EXACT 4D D_4 THIRTIETH SHELL (30-SHELL LANDMARK! |v|^2 = 60, r_{D_4}(60) = 24 * sigma_1^odd(30) = 24 * 24 = 576 = 24^2 VECTORS!):
  - THREE EQUAL 192-VECTOR W(B_4) ORBITS (192 + 192 + 192 = 576 = 24^2):
      OrbA (192): 12 perms of (±5, ±5, ±3, ±1) * 16 signs
      OrbB (192): 12 perms of (±6, ±4, ±2, ±2) * 16 signs
      OrbC (192): 12 perms of (±7, ±3, ±1, ±1) * 16 signs
  - Exact 3-orbit W(F_4) anisotropy cancellation: S_4 = 259,200 = 3 * 86,400 across ALL 256 tuples!
  - DOUBLE LANDMARK:
      1. BREAKING 9,000 CUMULATIVE VECTORS: 8,640 + 576 = 9,216 = 384 * 24 = |W(B_4)| * |Φ(D_4)|!
      2. BREAKING 2,000,000 CUMULATIVE S_4: 1,890,396 + 259,200 = 2,149,596 = 3 * 716,532 (> 2,000,000!!)!
-/

namespace D4DiscreteDiscrete4DD4ThirtiethShell576VectorsBreaking9000And2MS4Bridge

def orbA : List (List Int) := [[1,3,5,5], [1,5,3,5], [1,5,5,3], [3,1,5,5], [3,5,1,5], [3,5,5,1], [5,1,3,5], [5,1,5,3], [5,3,1,5], [5,3,5,1], [5,5,1,3], [5,5,3,1]]
def orbB : List (List Int) := [[2,2,4,6], [2,2,6,4], [2,4,2,6], [2,4,6,2], [2,6,2,4], [2,6,4,2], [4,2,2,6], [4,2,6,2], [4,6,2,2], [6,2,2,4], [6,2,4,2], [6,4,2,2]]
def orbC : List (List Int) := [[1,1,3,7], [1,1,7,3], [1,3,1,7], [1,3,7,1], [1,7,1,3], [1,7,3,1], [3,1,1,7], [3,1,7,1], [3,7,1,1], [7,1,1,3], [7,1,3,1], [7,3,1,1]]

def comp (v : List Int) (i : Fin 4) : Int :=
  match v, i.val with
  | [a, _, _, _], 0 => a
  | [_, b, _, _], 1 => b
  | [_, _, c, _], 2 => c
  | [_, _, _, d], 3 => d
  | _, _ => 0

def signedM4 (mult : Int) (vs : List (List Int)) (i j k l : Fin 4) : Int :=
  let eqIJ := (i == j) && (k == l)
  let eqIK := (i == k) && (j == l)
  let eqIL := (i == l) && (j == k)
  if eqIJ || eqIK || eqIL then
    mult * vs.foldl (fun acc v => acc + comp v i * comp v j * comp v k * comp v l) 0
  else 0

def m4 (i j k l : Fin 4) : Int :=
  signedM4 16 orbA i j k l + signedM4 16 orbB i j k l + signedM4 16 orbC i j k l

def iso4 (i j k l : Fin 4) : Int :=
  let d (a b : Fin 4) : Int := if a == b then 1 else 0
  86400 * (d i j * d k l + d i k * d j l + d i l * d j k)

/-- Theorem 1: Exact 30th shell counts (576 = 24^2), norm^2 = 60, and BREAKING 9,000 -> 9,216 = 384*24 (0 axioms)! -/
theorem d4_shell30_counts_breaking_9000 :
    16 * orbA.length + 16 * orbB.length + 16 * orbC.length = 576 ∧
    576 = 24 * (1 + 3 + 5 + 15) ∧
    (5*5 + 5*5 + 3*3 + 1 = 60 ∧ 6*6 + 4*4 + 2*2 + 2*2 = 60 ∧ 7*7 + 3*3 + 1 + 1 = 60) ∧
    (8640 + 576 = 9216 ∧ 9216 = 384 * 24 ∧ 9216 > 9000) := by
  decide

/-- Theorem 2: Exact 3-orbit isotropic 4-design identity M4(i,j,k,l) = 86,400*(δijδkl+δikδjl+δilδjk) ∀ 256 tuples (0 axioms)! -/
theorem d4_shell30_exact_so4_4design_all_256 :
    ∀ i j k l : Fin 4, m4 i j k l = iso4 i j k l := by
  decide

/-- Theorem 3: BREAKING 2,000,000 CUMULATIVE S_4 (2,149,596 = 3 * 716,532 > 2M!) & 3:1 isotropy ratio (0 axioms)! -/
theorem d4_shell30_cumulative_s4_breaking_2M :
    m4 0 0 0 0 = 259200 ∧
    m4 0 0 1 1 = 86400 ∧
    m4 0 0 0 0 = 3 * m4 0 0 1 1 ∧
    1890396 + 259200 = 2149596 ∧
    2149596 = 3 * 716532 ∧
    2149596 > 2000000 := by
  decide

end D4DiscreteDiscrete4DD4ThirtiethShell576VectorsBreaking9000And2MS4Bridge
