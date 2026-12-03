/-
  D4DiscreteDiscrete4DD4LongRoots24SecondShellIsotropyBridge.lean
  Constructive Flagship Bridge #601 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Second Shell = 24 Long Roots of F_4 (8 Axis ±2 e_i + 16 Hypercube Corners (±1,±1,±1,±1)):
  - Every one of the 24 long roots lies in D_4 (even coordinate sum) with exact squared norm ||r||^2 = 4!
  - Exact 2nd-moment SO(4) isotropy: Σ r_μ r_ν = 24 δ_{μν} on ALL 16 pairs!
  - Exact 4th-moment SO(4) SPHERICAL 4-DESIGN isotropy across ALL 256 index quadruples:
      Σ r_μ r_ν r_ρ r_σ = 16 * (δ_{μν} δ_{ρσ} + δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ})!
    (BOTH the 1st shell and 2nd shell of 4D D_4 are independently exact SO(4) spherical 4-designs!)
-/

namespace D4DiscreteDiscrete4DD4LongRoots24SecondShellIsotropyBridge

abbrev Vec4 := Fin 4 → Int

def v4 (a b c d : Int) : Vec4
  | 0 => a | 1 => b | 2 => c | 3 => d

def d4LongRoots : List Vec4 :=
  [ v4  2  0  0  0, v4 (-2) 0  0  0, v4  0  2  0  0, v4  0 (-2) 0  0,
    v4  0  0  2  0, v4  0  0 (-2) 0, v4  0  0  0  2, v4  0  0  0 (-2),
    v4  1  1  1  1, v4  1  1  1 (-1), v4  1  1 (-1)  1, v4  1  1 (-1) (-1),
    v4  1 (-1)  1  1, v4  1 (-1)  1 (-1), v4  1 (-1) (-1)  1, v4  1 (-1) (-1) (-1),
    v4 (-1)  1  1  1, v4 (-1)  1  1 (-1), v4 (-1)  1 (-1)  1, v4 (-1)  1 (-1) (-1),
    v4 (-1) (-1)  1  1, v4 (-1) (-1)  1 (-1), v4 (-1) (-1) (-1)  1, v4 (-1) (-1) (-1) (-1) ]

def dot4 (u v : Vec4) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
def kron (a b : Fin 4) : Int := if a = b then 1 else 0

def mom2 (μ ν : Fin 4) : Int := d4LongRoots.foldl (fun acc r => acc + r μ * r ν) 0
def mom4 (μ ν ρ σ : Fin 4) : Int := d4LongRoots.foldl (fun acc r => acc + r μ * r ν * r ρ * r σ) 0
def iso4 (μ ν ρ σ : Fin 4) : Int := 16 * (kron μ ν * kron ρ σ + kron μ ρ * kron ν σ + kron μ σ * kron ν ρ)

/-- Theorem 1: All 24 long roots lie in D_4 (even sum) with exact squared norm ||r||^2 = 4! -/
theorem d4_24_long_roots_norm4_and_in_d4 :
    d4LongRoots.length = 24 ∧
    d4LongRoots.all (fun r => dot4 r r == 4) = true ∧
    d4LongRoots.all (fun r => (r 0 + r 1 + r 2 + r 3) % 2 == 0) = true := by
  decide

/-- Theorem 2: Exact 2nd-moment SO(4) isotropy Σ r_μ r_ν = 24 δ_{μν} on ALL 16 pairs! -/
theorem d4_24_long_roots_second_moment_isotropy :
    ∀ μ ν : Fin 4, mom2 μ ν = if μ = ν then 24 else 0 := by
  decide

/-- Theorem 3: Exact 4th-moment SO(4) spherical 4-design Σ r_μ r_ν r_ρ r_σ = 16(δδ+δδ+δδ) on ALL 256 tuples! -/
theorem d4_24_long_roots_fourth_moment_spherical_4design_all_256 :
    ∀ μ ν ρ σ : Fin 4, mom4 μ ν ρ σ = iso4 μ ν ρ σ := by
  decide

end D4DiscreteDiscrete4DD4LongRoots24SecondShellIsotropyBridge
