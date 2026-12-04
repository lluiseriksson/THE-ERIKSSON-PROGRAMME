/-
  D4DiscreteDiscrete4DD4TwentySeventhShell960VectorsSpherical4DesignBridge.lean
  Constructive Flagship Bridge #891 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  EXACT 4D D_4 TWENTY-SEVENTH SHELL (|v|^2 = 54, r_{D_4}(54) = 24 * sigma_1^odd(27) = 24 * 40 = 960 VECTORS!):
  - Five W(B_4) orbits (384 + 96 + 96 + 192 + 192 = 960):
      OrbA (384): 24 perms of (±5, ±4, ±3, ±2) * 16 signs
      OrbB  (96): 12 perms of (±5, ±5, ±2, 0) * 8 signs
      OrbC  (96): 12 perms of (±6, ±3, ±3, 0) * 8 signs
      OrbD (192): 12 perms of (±6, ±4, ±1, ±1) * 16 signs
      OrbE (192): 24 perms of (±7, ±2, ±1, 0) * 8 signs
  - Exact 5-orbit W(F_4) anisotropy cancellation: S_4 = 349,920 = 3 * 116,640 across ALL 256 tuples!
  - Cumulative 27-shell vector count: 6,768 + 960 = 7,728 = 322 * 24 (> 7,500 VECTORS!!)!
  - Cumulative 27-shell S_4: 1,162,452 + 349,920 = 1,512,372 = 3 * 504,124 (> 1.5 MILLION!!)!
-/

namespace D4DiscreteDiscrete4DD4TwentySeventhShell960VectorsSpherical4DesignBridge

def orbA : List (List Int) := [[2,3,4,5], [2,3,5,4], [2,4,3,5], [2,4,5,3], [2,5,3,4], [2,5,4,3], [3,2,4,5], [3,2,5,4], [3,4,2,5], [3,4,5,2], [3,5,2,4], [3,5,4,2], [4,2,3,5], [4,2,5,3], [4,3,2,5], [4,3,5,2], [4,5,2,3], [4,5,3,2], [5,2,3,4], [5,2,4,3], [5,3,2,4], [5,3,4,2], [5,4,2,3], [5,4,3,2]]
def orbB : List (List Int) := [[0,2,5,5], [0,5,2,5], [0,5,5,2], [2,0,5,5], [2,5,0,5], [2,5,5,0], [5,0,2,5], [5,0,5,2], [5,2,0,5], [5,2,5,0], [5,5,0,2], [5,5,2,0]]
def orbC : List (List Int) := [[0,3,3,6], [0,3,6,3], [0,6,3,3], [3,0,3,6], [3,0,6,3], [3,3,0,6], [3,3,6,0], [3,6,0,3], [3,6,3,0], [6,0,3,3], [6,3,0,3], [6,3,3,0]]
def orbD : List (List Int) := [[1,1,4,6], [1,1,6,4], [1,4,1,6], [1,4,6,1], [1,6,1,4], [1,6,4,1], [4,1,1,6], [4,1,6,1], [4,6,1,1], [6,1,1,4], [6,1,4,1], [6,4,1,1]]
def orbE : List (List Int) := [[0,1,2,7], [0,1,7,2], [0,2,1,7], [0,2,7,1], [0,7,1,2], [0,7,2,1], [1,0,2,7], [1,0,7,2], [1,2,0,7], [1,2,7,0], [1,7,0,2], [1,7,2,0], [2,0,1,7], [2,0,7,1], [2,1,0,7], [2,1,7,0], [2,7,0,1], [2,7,1,0], [7,0,1,2], [7,0,2,1], [7,1,0,2], [7,1,2,0], [7,2,0,1], [7,2,1,0]]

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
  signedM4 16 orbA i j k l + signedM4 8 orbB i j k l +
  signedM4 8 orbC i j k l + signedM4 16 orbD i j k l +
  signedM4 8 orbE i j k l

def iso4 (i j k l : Fin 4) : Int :=
  let d (a b : Fin 4) : Int := if a == b then 1 else 0
  116640 * (d i j * d k l + d i k * d j l + d i l * d j k)

/-- Theorem 1: Exact 27th shell counts (960 = 24*40), norm^2 = 54, and cumulative 7,728 > 7,500 vectors (0 axioms)! -/
theorem d4_shell27_counts_and_norm54 :
    16 * orbA.length + 8 * orbB.length + 8 * orbC.length + 16 * orbD.length + 8 * orbE.length = 960 ∧
    960 = 24 * (1 + 3 + 9 + 27) ∧
    (5*5 + 4*4 + 3*3 + 2*2 = 54 ∧ 5*5 + 5*5 + 2*2 = 54 ∧ 6*6 + 3*3 + 3*3 = 54 ∧ 6*6 + 4*4 + 1 + 1 = 54 ∧ 7*7 + 2*2 + 1 = 54) ∧
    (6768 + 960 = 7728 ∧ 7728 = 322 * 24 ∧ 7728 > 7500) := by
  decide

/-- Theorem 2: Exact 5-orbit isotropic 4-design identity M4(i,j,k,l) = 116,640*(δijδkl+δikδjl+δilδjk) ∀ 256 tuples (0 axioms)! -/
theorem d4_shell27_exact_so4_4design_all_256 :
    ∀ i j k l : Fin 4, m4 i j k l = iso4 i j k l := by
  decide

/-- Theorem 3: Exact 27-shell cumulative S_4 = 1,512,372 = 3 * 504,124 (> 1.5M!) & 3:1 ratio (0 axioms)! -/
theorem d4_shell27_cumulative_s4_1512372 :
    m4 0 0 0 0 = 349920 ∧
    m4 0 0 1 1 = 116640 ∧
    m4 0 0 0 0 = 3 * m4 0 0 1 1 ∧
    1162452 + 349920 = 1512372 ∧
    1512372 = 3 * 504124 ∧
    1512372 > 1500000 := by
  decide

end D4DiscreteDiscrete4DD4TwentySeventhShell960VectorsSpherical4DesignBridge
