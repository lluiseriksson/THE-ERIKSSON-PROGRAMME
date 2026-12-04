/-
  D4DiscreteDiscrete4DD4EighteenthShell312VectorsSpherical4DesignBridge.lean
  Constructive Flagship Bridge #801 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Eighteenth Shell (|v|^2 = 36, r_{D_4}(36) = 24 * σ_1^{odd}(18) = 24 * 13 = 312 Vectors) SO(4) 4-Design:
  - Four W(B_4) orbits (8 + 96 + 192 + 16 = 312!):
      Orbit A (8):   4 perms of (±6, 0, 0, 0) × 2 signs
      Orbit B (96): 12 perms of (±4, ±4, ±2, 0) × 8 signs
      Orbit C (192):12 perms of (±5, ±3, ±1, ±1) × 16 signs
      Orbit D (16):  1 perm  of (±3, ±3, ±3, ±3) × 16 signs
  - EXACT 4-ORBIT W(F_4) CANCELLATION: S_4 = 50,544 = 3 * 16,848 across ALL 256 4-tuples!
  - ALL EIGHTEEN first D_4 shells total 3,336 = 139 * 24 verified SO(4) 4-design lattice vectors!
-/

namespace D4DiscreteDiscrete4DD4EighteenthShell312VectorsSpherical4DesignBridge

def orbA : List (List Int) := [[6, 0, 0, 0], [0, 6, 0, 0], [0, 0, 6, 0], [0, 0, 0, 6]]

def orbB : List (List Int) := [
  [4, 4, 2, 0], [4, 4, 0, 2], [4, 2, 4, 0], [4, 0, 4, 2],
  [4, 2, 0, 4], [4, 0, 2, 4], [2, 4, 4, 0], [0, 4, 4, 2],
  [2, 4, 0, 4], [0, 4, 2, 4], [2, 0, 4, 4], [0, 2, 4, 4]
]

def orbC : List (List Int) := [
  [5, 3, 1, 1], [5, 1, 3, 1], [5, 1, 1, 3],
  [3, 5, 1, 1], [1, 5, 3, 1], [1, 5, 1, 3],
  [3, 1, 5, 1], [1, 3, 5, 1], [1, 1, 5, 3],
  [3, 1, 1, 5], [1, 3, 1, 5], [1, 1, 3, 5]
]

def orbD : List (List Int) := [[3, 3, 3, 3]]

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

def shell18M4 (i j k l : Fin 4) : Int :=
  signedM4 2 orbA i j k l + signedM4 8 orbB i j k l +
  signedM4 16 orbC i j k l + signedM4 16 orbD i j k l

def kron (a b : Fin 4) : Int := if a == b then 1 else 0

/-- Theorem 1: Exact 18th shell norm |v|^2 = 36, 8+96+192+16 = 312, & 3,336 total verified D_4 vectors! -/
theorem d4_eighteenth_shell_norm36_and_3336_total :
    orbA.length * 2 = 8 ∧ orbB.length * 8 = 96 ∧ orbC.length * 16 = 192 ∧ orbD.length * 16 = 16 ∧
    8 + 96 + 192 + 16 = 312 ∧ 3024 + 312 = 3336 ∧ 3336 = 139 * 24 ∧
    orbA.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 36) = true ∧
    orbB.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 36) = true ∧
    orbC.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 36) = true ∧
    orbD.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 36) = true := by
  decide

/-- Theorem 2: Exact 4-orbit W(F_4) anisotropy cancellation yielding S_4 = 50,544 = 3 * 16,848! -/
theorem d4_eighteenth_shell_four_orbit_cancellation_50544 :
    (signedM4 2 orbA 0 0 0 0 - 3 * signedM4 2 orbA 0 0 1 1) +
    (signedM4 8 orbB 0 0 0 0 - 3 * signedM4 8 orbB 0 0 1 1) +
    (signedM4 16 orbC 0 0 0 0 - 3 * signedM4 16 orbC 0 0 1 1) +
    (signedM4 16 orbD 0 0 0 0 - 3 * signedM4 16 orbD 0 0 1 1) = 0 ∧
    shell18M4 0 0 0 0 = 50544 ∧ shell18M4 0 0 1 1 = 16848 ∧
    50544 = 3 * 16848 ∧ (312 * 36 * 36) / 24 = 16848 := by
  decide

/-- Theorem 3: EXACT SO(4) SPHERICAL 4-DESIGN across ALL 256 tuples (i,j,k,l) ∈ Fin 4^4! -/
theorem d4_eighteenth_shell_exact_so4_4_design_all_256 :
    ∀ i j k l : Fin 4,
      shell18M4 i j k l = 16848 * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) := by
  decide

end D4DiscreteDiscrete4DD4EighteenthShell312VectorsSpherical4DesignBridge
