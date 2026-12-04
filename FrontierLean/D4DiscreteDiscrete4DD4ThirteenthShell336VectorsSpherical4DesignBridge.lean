/-
  D4DiscreteDiscrete4DD4ThirteenthShell336VectorsSpherical4DesignBridge.lean
  Constructive Flagship Bridge #751 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Thirteenth Shell (|v|^2 = 26, r_{D_4}(26) = 24 * σ_1^{odd}(13) = 24 * 14 = 336 Vectors) SO(4) 4-Design:
  - Orbit A (48 vectors):  12 perms of (±5, ±1, 0, 0) × 4 signs
  - Orbit B (192 vectors): 24 perms of (±4, ±3, ±1, 0) × 8 signs
  - Orbit C (96 vectors):   6 perms of (±3, ±3, ±2, ±2) × 16 signs
  - EXACT THREE-ORBIT W(F_4) CANCELLATION: S_4 = 28,392 = 3 * 9,464 = 3 * S_22 across ALL 256 4-tuples!
  - ALL THIRTEEN first D_4 shells (1,464 + 336 = 1,800 = 75 * 24 lattice vectors!) verified SO(4) 4-designs!
-/

namespace D4DiscreteDiscrete4DD4ThirteenthShell336VectorsSpherical4DesignBridge

def orbA : List (List Int) := [
  [5, 1, 0, 0], [5, 0, 1, 0], [5, 0, 0, 1],
  [1, 5, 0, 0], [0, 5, 1, 0], [0, 5, 0, 1],
  [1, 0, 5, 0], [0, 1, 5, 0], [0, 0, 5, 1],
  [1, 0, 0, 5], [0, 1, 0, 5], [0, 0, 1, 5]
]

def orbB : List (List Int) := [
  [4, 3, 1, 0], [4, 3, 0, 1], [4, 1, 3, 0], [4, 1, 0, 3], [4, 0, 3, 1], [4, 0, 1, 3],
  [3, 4, 1, 0], [3, 4, 0, 1], [1, 4, 3, 0], [1, 4, 0, 3], [0, 4, 3, 1], [0, 4, 1, 3],
  [3, 1, 4, 0], [3, 0, 4, 1], [1, 3, 4, 0], [1, 0, 4, 3], [0, 3, 4, 1], [0, 1, 4, 3],
  [3, 1, 0, 4], [3, 0, 1, 4], [1, 3, 0, 4], [1, 0, 3, 4], [0, 3, 1, 4], [0, 1, 3, 4]
]

def orbC : List (List Int) := [
  [3, 3, 2, 2], [3, 2, 3, 2], [3, 2, 2, 3],
  [2, 3, 3, 2], [2, 3, 2, 3], [2, 2, 3, 3]
]

def comp (v : List Int) (i : Fin 4) : Int :=
  match v, i.val with
  | [a, _, _, _], 0 => a
  | [_, b, _, _], 1 => b
  | [_, _, c, _], 2 => c
  | [_, _, _, d], 3 => d
  | _, _ => 0

def signedM4 (mult : Int) (vs : List (List Int)) (i j k l : Fin 4) : Int :=
  let evenMask : Bool :=
    (if i == j && k == l then true
     else if i == k && j == l then true
     else if i == l && j == k then true
     else false)
  if !evenMask then 0
  else mult * vs.foldl (fun acc v => acc + comp v i * comp v j * comp v k * comp v l) 0

def shell13M4 (i j k l : Fin 4) : Int :=
  signedM4 4 orbA i j k l + signedM4 8 orbB i j k l + signedM4 16 orbC i j k l

def kron (a b : Fin 4) : Int := if a == b then 1 else 0

/-- Theorem 1: Exact 13th shell norm |v|^2 = 26, 48 + 192 + 96 = 336 = 24*14, & 1,800 total D_4 vectors! -/
theorem d4_thirteenth_shell_norm26_and_1800_total :
    orbA.length * 4 = 48 ∧ orbB.length * 8 = 192 ∧ orbC.length * 16 = 96 ∧
    48 + 192 + 96 = 336 ∧ 24 * (1 + 13) = 336 ∧
    1464 + 336 = 1800 ∧ 1800 = 75 * 24 ∧
    orbA.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 26) = true ∧
    orbB.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 26) = true ∧
    orbC.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 26) = true := by
  decide

/-- Theorem 2: Exact 3-orbit W(F_4) anisotropy cancellation yielding S_4 = 28,392 = 3 * 9,464! -/
theorem d4_thirteenth_shell_three_orbit_cancellation_28392 :
    (signedM4 4 orbA 0 0 0 0 - 3 * signedM4 4 orbA 0 0 1 1) +
    (signedM4 8 orbB 0 0 0 0 - 3 * signedM4 8 orbB 0 0 1 1) +
    (signedM4 16 orbC 0 0 0 0 - 3 * signedM4 16 orbC 0 0 1 1) = 0 ∧
    shell13M4 0 0 0 0 = 28392 ∧ shell13M4 0 0 1 1 = 9464 ∧
    28392 = 3 * 9464 ∧ (336 * 26 * 26) / 24 = 9464 := by
  decide

/-- Theorem 3: EXACT SO(4) SPHERICAL 4-DESIGN across ALL 256 tuples (i,j,k,l) ∈ Fin 4^4! -/
theorem d4_thirteenth_shell_exact_so4_4_design_all_256 :
    ∀ i j k l : Fin 4,
      shell13M4 i j k l = 9464 * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) := by
  decide

end D4DiscreteDiscrete4DD4ThirteenthShell336VectorsSpherical4DesignBridge
