/-
  D4DiscreteDiscrete4DD4FifthShell144VectorsSpherical4DesignBridge.lean
  Constructive Flagship Bridge #661 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Fifth Lattice Shell (144 Vectors of Norm ||v||^2 = 10, r_{D_4}(10) = 24*(1+5) = 144):
  Splits into TWO distinct W(B_4) hyperoctahedral orbits that are NOT individually isotropic,
  yet their W(F_4) union is an EXACT SO(4) SPHERICAL 4-DESIGN!
  - Orbit A: 12 perms of (±3, ±1, 0, 0) × 4 signs = 48 vectors (Σ v_μ^4 = 984, Σ v_μ^2 v_ν^2 = 72 — anisotropic!),
  - Orbit B:  6 perms of (±2, ±2, ±1, ±1) × 16 signs = 96 vectors (Σ v_μ^4 = 816, Σ v_μ^2 v_ν^2 = 528 — anisotropic!),
  - Union A ⊔ B (48 + 96 = 144 vectors):
      Σ v_μ^2 = 360 (∀ μ),
      Σ v_μ^4 = 984 + 816 = 1,800 (∀ μ),
      Σ v_μ^2 v_ν^2 = 72 + 528 = 600 (∀ μ ≠ ν),
      with EXACT SO(4) 3 : 1 isotropic ratio 1,800 = 3 * 600!!
  (ALL FIVE first shells of 4D D_4 — 24, 24, 96, 24, 144 = 312 vectors — are formally verified SO(4) 4-designs!)
-/

namespace D4DiscreteDiscrete4DD4FifthShell144VectorsSpherical4DesignBridge

abbrev Vec4 := Fin 4 → Int

def v4 (a b c d : Int) : Vec4
  | 0 => a | 1 => b | 2 => c | 3 => d

/-- 12 unsigned permutations of (3, 1, 0, 0), each representing 4 sign-flipped vectors (48 total). -/
def orbitA : List Vec4 :=
  [ v4 3 1 0 0, v4 3 0 1 0, v4 3 0 0 1,
    v4 1 3 0 0, v4 0 3 1 0, v4 0 3 0 1,
    v4 1 0 3 0, v4 0 1 3 0, v4 0 0 3 1,
    v4 1 0 0 3, v4 0 1 0 3, v4 0 0 1 3 ]

/-- 6 unsigned permutations of (2, 2, 1, 1), each representing 16 sign-flipped vectors (96 total). -/
def orbitB : List Vec4 :=
  [ v4 2 2 1 1, v4 2 1 2 1, v4 2 1 1 2,
    v4 1 2 2 1, v4 1 2 1 2, v4 1 1 2 2 ]

def dot4 (u v : Vec4) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def mom2Diag (μ : Fin 4) : Int :=
  4 * orbitA.foldl (fun acc r => acc + r μ * r μ) 0 +
  16 * orbitB.foldl (fun acc r => acc + r μ * r μ) 0

def mom4Diag (μ : Fin 4) : Int :=
  4 * orbitA.foldl (fun acc r => acc + r μ * r μ * r μ * r μ) 0 +
  16 * orbitB.foldl (fun acc r => acc + r μ * r μ * r μ * r μ) 0

def mom4Pair (μ ν : Fin 4) : Int :=
  4 * orbitA.foldl (fun acc r => acc + r μ * r μ * r ν * r ν) 0 +
  16 * orbitB.foldl (fun acc r => acc + r μ * r μ * r ν * r ν) 0

/-- Theorem 1: All 144 (= 48 + 96) fifth-shell vectors lie in D_4 with exact norm ||v||^2 = 10! -/
theorem d4_fifth_shell_144_vectors_norm10_and_in_d4 :
    orbitA.length * 4 + orbitB.length * 16 = 144 ∧
    orbitA.all (fun r => dot4 r r == 10 && (r 0 + r 1 + r 2 + r 3) % 2 == 0) = true ∧
    orbitB.all (fun r => dot4 r r == 10 && (r 0 + r 1 + r 2 + r 3) % 2 == 0) = true := by
  decide

/-- Theorem 2: Exact 2nd-moment SO(4) isotropy Σ v_μ^2 = 360 for ALL μ ∈ Fin 4! -/
theorem d4_fifth_shell_second_moment_isotropy :
    ∀ μ : Fin 4, mom2Diag μ = 360 := by
  decide

/-- Theorem 3: Exact W(F_4) cancellation of W(B_4) anisotropy: Σ v_μ^4 = 1800 = 3 * 600 = 3 * Σ v_μ^2 v_ν^2! -/
theorem d4_fifth_shell_wf4_spherical_4design_cancellation :
    (∀ μ : Fin 4, mom4Diag μ = 1800) ∧
    (∀ μ ν : Fin 4, μ ≠ ν → mom4Pair μ ν = 600) ∧
    1800 = 3 * 600 ∧ 984 + 816 = 1800 ∧ 72 + 528 = 600 := by
  decide

end D4DiscreteDiscrete4DD4FifthShell144VectorsSpherical4DesignBridge
