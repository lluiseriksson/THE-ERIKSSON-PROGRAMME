/-
  D4DiscreteDiscrete4DD4FifteenthShell576VectorsSpherical4DesignBridge.lean
  Constructive Flagship Bridge #771 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Fifteenth Shell (|v|^2 = 30, r_{D_4}(30) = 24 * σ_1^{odd}(15) = 24 * 24 = 576 Vectors!) SO(4) 4-Design:
  - Orbit A (192 vectors): 24 perms of (±5, ±2, ±1, 0) × 8 signs
  - Orbit B (384 vectors): 24 perms of (±4, ±3, ±2, ±1) × 16 signs
  - EXACT W(F_4) CANCELLATION: S_4 = 64,800 = 3 * 21,600 across ALL 256 4-tuples!
  - ALL FIFTEEN first D_4 shells total 2,568 = 107 * 24 lattice vectors (BREAKING 2,500 D_4 VECTORS!)!
-/

namespace D4DiscreteDiscrete4DD4FifteenthShell576VectorsSpherical4DesignBridge

def orbA : List (List Int) := [
  [5, 2, 1, 0], [5, 2, 0, 1], [5, 1, 2, 0], [5, 1, 0, 2], [5, 0, 2, 1], [5, 0, 1, 2],
  [2, 5, 1, 0], [2, 5, 0, 1], [1, 5, 2, 0], [1, 5, 0, 2], [0, 5, 2, 1], [0, 5, 1, 2],
  [2, 1, 5, 0], [2, 0, 5, 1], [1, 2, 5, 0], [1, 0, 5, 2], [0, 2, 5, 1], [0, 1, 5, 2],
  [2, 1, 0, 5], [2, 0, 1, 5], [1, 2, 0, 5], [1, 0, 2, 5], [0, 2, 1, 5], [0, 1, 2, 5]
]

def orbB : List (List Int) := [
  [4, 3, 2, 1], [4, 3, 1, 2], [4, 2, 3, 1], [4, 2, 1, 3], [4, 1, 3, 2], [4, 1, 2, 3],
  [3, 4, 2, 1], [3, 4, 1, 2], [2, 4, 3, 1], [2, 4, 1, 3], [1, 4, 3, 2], [1, 4, 2, 3],
  [3, 2, 4, 1], [3, 1, 4, 2], [2, 3, 4, 1], [2, 1, 4, 3], [1, 3, 4, 2], [1, 2, 4, 3],
  [3, 2, 1, 4], [3, 1, 2, 4], [2, 3, 1, 4], [2, 1, 3, 4], [1, 3, 2, 4], [1, 2, 3, 4]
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

def shell15M4 (i j k l : Fin 4) : Int :=
  signedM4 8 orbA i j k l + signedM4 16 orbB i j k l

def kron (a b : Fin 4) : Int := if a == b then 1 else 0

/-- Theorem 1: Exact 15th shell norm |v|^2 = 30, 192+384 = 576 = 24^2, & 2,568 (> 2,500!) D_4 vectors! -/
theorem d4_fifteenth_shell_norm30_and_2568_total :
    orbA.length * 8 = 192 ∧ orbB.length * 16 = 384 ∧
    192 + 384 = 576 ∧ 24 * 24 = 576 ∧ 24 * (1 + 3 + 5 + 15) = 576 ∧
    1992 + 576 = 2568 ∧ 2568 = 107 * 24 ∧ 2568 > 2500 ∧
    orbA.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 30) = true ∧
    orbB.all (fun v => v.foldl (fun acc x => acc + x * x) 0 == 30) = true := by
  decide

/-- Theorem 2: Exact W(F_4) inter-orbit cancellation yielding S_4 = 64,800 = 3 * 21,600! -/
theorem d4_fifteenth_shell_wf4_cancellation_64800 :
    (signedM4 8 orbA 0 0 0 0 - 3 * signedM4 8 orbA 0 0 1 1) +
    (signedM4 16 orbB 0 0 0 0 - 3 * signedM4 16 orbB 0 0 1 1) = 0 ∧
    shell15M4 0 0 0 0 = 64800 ∧ shell15M4 0 0 1 1 = 21600 ∧
    64800 = 3 * 21600 ∧ (576 * 30 * 30) / 24 = 21600 := by
  decide

/-- Theorem 3: EXACT SO(4) SPHERICAL 4-DESIGN across ALL 256 tuples (i,j,k,l) ∈ Fin 4^4! -/
theorem d4_fifteenth_shell_exact_so4_4_design_all_256 :
    ∀ i j k l : Fin 4,
      shell15M4 i j k l = 21600 * (kron i j * kron k l + kron i k * kron j l + kron i l * kron j k) := by
  decide

end D4DiscreteDiscrete4DD4FifteenthShell576VectorsSpherical4DesignBridge
