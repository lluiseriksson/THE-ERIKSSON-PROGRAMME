/-
  D4DiscreteDiscrete4DD4ThirdShell96VectorsSpherical4DesignBridge.lean
  Constructive Flagship Bridge #611 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Third Lattice Shell (96 Vectors of Norm ||v||^2 = 6: Permutations of (±2, ±1, ±1, 0)):
  Factored cleanly into the 12 coordinate-permutation orbits × 8 independent sign choices (12 * 8 = 96):
  - Every single orbit has exact squared norm 2^2 + 1^2 + 1^2 + 0^2 = 6 and even sum (lies in D_4)!
  - Exact 2nd-moment SO(4) isotropy: 8 * Σ_{o ∈ 12} o_μ^2 = 144 (every μ), off-diagonal = 0 by sign parity!
  - Exact 4th-moment SO(4) SPHERICAL 4-DESIGN isotropy:
      8 * Σ_{o ∈ 12} o_μ^4 = 432  (∀ μ),   8 * Σ_{o ∈ 12} o_μ^2 o_ν^2 = 144  (∀ μ ≠ ν),
      with EXACT SO(4) 3 : 1 ratio 432 = 3 * 144 (because W(F_4) has NO degree-4 harmonic invariant!)!
-/

namespace D4DiscreteDiscrete4DD4ThirdShell96VectorsSpherical4DesignBridge

abbrev Vec4 := Fin 4 → Int

def v4 (a b c d : Int) : Vec4
  | 0 => a | 1 => b | 2 => c | 3 => d

/-- All 12 unsigned coordinate permutations of (2, 1, 1, 0); each represents 8 sign-flipped D_4 vectors (96 total). -/
def shell3Orbits : List Vec4 :=
  [ v4 2 1 1 0, v4 2 1 0 1, v4 2 0 1 1,
    v4 1 2 1 0, v4 1 2 0 1, v4 0 2 1 1,
    v4 1 1 2 0, v4 1 0 2 1, v4 0 1 2 1,
    v4 1 1 0 2, v4 1 0 1 2, v4 0 1 1 2 ]

def dot4 (u v : Vec4) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def mom2Diag (μ : Fin 4) : Int := 8 * shell3Orbits.foldl (fun acc r => acc + r μ * r μ) 0
def mom4Diag (μ : Fin 4) : Int := 8 * shell3Orbits.foldl (fun acc r => acc + r μ * r μ * r μ * r μ) 0
def mom4Pair (μ ν : Fin 4) : Int := 8 * shell3Orbits.foldl (fun acc r => acc + r μ * r μ * r ν * r ν) 0

/-- Theorem 1: All 12 orbits (96 vectors) lie in D_4 (even sum) with exact norm ||v||^2 = 6! -/
theorem d4_third_shell_96_vectors_norm6_and_in_d4 :
    shell3Orbits.length * 8 = 96 ∧
    shell3Orbits.all (fun r => dot4 r r == 6) = true ∧
    shell3Orbits.all (fun r => (r 0 + r 1 + r 2 + r 3) % 2 == 0) = true := by
  decide

/-- Theorem 2: Exact 2nd-moment SO(4) isotropy Σ v_μ^2 = 144 for ALL μ ∈ Fin 4! -/
theorem d4_third_shell_second_moment_isotropy :
    ∀ μ : Fin 4, mom2Diag μ = 144 := by
  decide

/-- Theorem 3: Exact 4th-moment SO(4) spherical 4-design: Σ v_μ^4 = 432 = 3 * 144 = 3 * Σ v_μ^2 v_ν^2! -/
theorem d4_third_shell_fourth_moment_spherical_4design :
    (∀ μ : Fin 4, mom4Diag μ = 432) ∧
    (∀ μ ν : Fin 4, μ ≠ ν → mom4Pair μ ν = 144) ∧
    432 = 3 * 144 := by
  decide

end D4DiscreteDiscrete4DD4ThirdShell96VectorsSpherical4DesignBridge
