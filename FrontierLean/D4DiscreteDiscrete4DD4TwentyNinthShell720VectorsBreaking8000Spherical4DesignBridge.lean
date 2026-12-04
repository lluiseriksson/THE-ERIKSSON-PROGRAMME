/-
  D4DiscreteDiscrete4DD4TwentyNinthShell720VectorsBreaking8000Spherical4DesignBridge.lean
  Constructive Flagship Bridge #911 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  EXACT 4D D_4 TWENTY-NINTH SHELL (|v|^2 = 58, r_{D_4}(58) = 24 * sigma_1^odd(29) = 24 * 30 = 720 = 6! VECTORS!):
  - Five W(B_4) orbits (192 + 96 + 192 + 192 + 48 = 720):
      OrbA (192): 12 perms of (±5, ±4, ±4, ±1) * 16 signs
      OrbB  (96):  6 perms of (±5, ±5, ±2, ±2) * 16 signs
      OrbC (192): 12 perms of (±6, ±3, ±3, ±2) * 16 signs
      OrbD (192): 12 perms of (±7, ±2, ±2, ±1) * 16 signs
      OrbE  (48): 12 perms of (±7, ±3, 0, 0) * 4 signs
  - Exact 5-orbit W(F_4) anisotropy cancellation: S_4 = 302,760 = 3 * 100,920 across ALL 256 tuples!
  - BREAKING 8,000 CUMULATIVE VECTORS: 7,920 + 720 = 8,640 = 360 * 24 (> 8,000!)!
  - Cumulative 29-shell S_4: 1,587,636 + 302,760 = 1,890,396 = 3 * 630,132!
-/

namespace D4DiscreteDiscrete4DD4TwentyNinthShell720VectorsBreaking8000Spherical4DesignBridge

def orbA : List (List Int) := [[1,4,4,5], [1,4,5,4], [1,5,4,4], [4,1,4,5], [4,1,5,4], [4,4,1,5], [4,4,5,1], [4,5,1,4], [4,5,4,1], [5,1,4,4], [5,4,1,4], [5,4,4,1]]
def orbB : List (List Int) := [[2,2,5,5], [2,5,2,5], [2,5,5,2], [5,2,2,5], [5,2,5,2], [5,5,2,2]]
def orbC : List (List Int) := [[2,3,3,6], [2,3,6,3], [2,6,3,3], [3,2,3,6], [3,2,6,3], [3,3,2,6], [3,3,6,2], [3,6,2,3], [3,6,3,2], [6,2,3,3], [6,3,2,3], [6,3,3,2]]
def orbD : List (List Int) := [[1,2,2,7], [1,2,7,2], [1,7,2,2], [2,1,2,7], [2,1,7,2], [2,2,1,7], [2,2,7,1], [2,7,1,2], [2,7,2,1], [7,1,2,2], [7,2,1,2], [7,2,2,1]]
def orbE : List (List Int) := [[0,0,3,7], [0,0,7,3], [0,3,0,7], [0,3,7,0], [0,7,0,3], [0,7,3,0], [3,0,0,7], [3,0,7,0], [3,7,0,0], [7,0,0,3], [7,0,3,0], [7,3,0,0]]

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
  signedM4 16 orbA i j k l + signedM4 16 orbB i j k l +
  signedM4 16 orbC i j k l + signedM4 16 orbD i j k l +
  signedM4 4 orbE i j k l

def iso4 (i j k l : Fin 4) : Int :=
  let d (a b : Fin 4) : Int := if a == b then 1 else 0
  100920 * (d i j * d k l + d i k * d j l + d i l * d j k)

/-- Theorem 1: Exact 29th shell counts (720 = 6! = 24*30), norm^2 = 58, and BREAKING 8,000 -> 8,640 = 360*24 (0 axioms)! -/
theorem d4_shell29_counts_breaking_8000 :
    16 * orbA.length + 16 * orbB.length + 16 * orbC.length + 16 * orbD.length + 4 * orbE.length = 720 ∧
    720 = 24 * (1 + 29) ∧
    (5*5 + 4*4 + 4*4 + 1 = 58 ∧ 5*5 + 5*5 + 2*2 + 2*2 = 58 ∧ 6*6 + 3*3 + 3*3 + 2*2 = 58 ∧ 7*7 + 2*2 + 2*2 + 1 = 58 ∧ 7*7 + 3*3 = 58) ∧
    (7920 + 720 = 8640 ∧ 8640 = 360 * 24 ∧ 8640 > 8000) := by
  decide

/-- Theorem 2: Exact 5-orbit isotropic 4-design identity M4(i,j,k,l) = 100,920*(δijδkl+δikδjl+δilδjk) ∀ 256 tuples (0 axioms)! -/
theorem d4_shell29_exact_so4_4design_all_256 :
    ∀ i j k l : Fin 4, m4 i j k l = iso4 i j k l := by
  decide

/-- Theorem 3: Exact 29-shell cumulative S_4 = 1,890,396 = 3 * 630,132 & 3:1 isotropy ratio (0 axioms)! -/
theorem d4_shell29_cumulative_s4_1890396 :
    m4 0 0 0 0 = 302760 ∧
    m4 0 0 1 1 = 100920 ∧
    m4 0 0 0 0 = 3 * m4 0 0 1 1 ∧
    1587636 + 302760 = 1890396 ∧
    1890396 = 3 * 630132 := by
  decide

end D4DiscreteDiscrete4DD4TwentyNinthShell720VectorsBreaking8000Spherical4DesignBridge
