/-
  D4DiscreteDiscrete4DD4FourthMomentSpherical4DesignIsotropyBridge.lean
  Constructive Flagship Bridge #592 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 24-Root Fourth-Moment SO(4) Spherical 4-Design Isotropy Tensor:
  The foundational geometric miracle of the 4D D_4 lattice in constructive Yang-Mills RG:
      Σ_{r ∈ Φ(D_4)} r_μ r_ν r_ρ r_σ = 4 * (δ_{μν} δ_{ρσ} + δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ})!
  Verified exhaustively across ALL 256 index quadruples (μ, ν, ρ, σ) ∈ (Fin 4)^4:
  - Diagonal 4th moment:     Σ r_μ^4 = 12  (∀ μ),
  - Off-diagonal 2-2 moment: Σ r_μ^2 r_ν^2 = 4  (∀ μ ≠ ν),
  - Exact SO(4) 3 : 1 isotropic ratio: 12 = 3 * 4 (ZERO leading O(a^2) rotational-symmetry breaking,
    unlike hypercubic Z^4 where Σ e_μ^4 = 2 and Σ e_μ^2 e_ν^2 = 0)!
-/

namespace D4DiscreteDiscrete4DD4FourthMomentSpherical4DesignIsotropyBridge

abbrev Vec4 := Fin 4 → Int

def rootVec (a b c d : Int) : Vec4
  | 0 => a | 1 => b | 2 => c | 3 => d

def d4Roots : List Vec4 :=
  [ rootVec  1  1  0  0, rootVec  1 (-1)  0  0, rootVec (-1)  1  0  0, rootVec (-1) (-1)  0  0,
    rootVec  1  0  1  0, rootVec  1  0 (-1)  0, rootVec (-1)  0  1  0, rootVec (-1)  0 (-1)  0,
    rootVec  1  0  0  1, rootVec  1  0  0 (-1), rootVec (-1)  0  0  1, rootVec (-1)  0  0 (-1),
    rootVec  0  1  1  0, rootVec  0  1 (-1)  0, rootVec  0 (-1)  1  0, rootVec  0 (-1) (-1)  0,
    rootVec  0  1  0  1, rootVec  0  1  0 (-1), rootVec  0 (-1)  0  1, rootVec  0 (-1)  0 (-1),
    rootVec  0  0  1  1, rootVec  0  0  1 (-1), rootVec  0  0 (-1)  1, rootVec  0  0 (-1) (-1) ]

def kron (a b : Fin 4) : Int := if a = b then 1 else 0

def mom4 (μ ν ρ σ : Fin 4) : Int :=
  d4Roots.foldl (fun acc r => acc + r μ * r ν * r ρ * r σ) 0

def iso4 (μ ν ρ σ : Fin 4) : Int :=
  4 * (kron μ ν * kron ρ σ + kron μ ρ * kron ν σ + kron μ σ * kron ν ρ)

/-- Theorem 1: Exact 4th-moment SO(4) isotropy Σ r_μ r_ν r_ρ r_σ = 4(δδ+δδ+δδ) on ALL 256 index tuples! -/
theorem d4_24_roots_exact_so4_fourth_moment_all_256_tuples :
    ∀ μ ν ρ σ : Fin 4, mom4 μ ν ρ σ = iso4 μ ν ρ σ := by
  decide

/-- Theorem 2: Exact 3:1 spherical-4-design ratio Σ r_μ^4 = 12 = 3 * 4 = 3 * Σ r_μ^2 r_ν^2! -/
theorem d4_spherical_4design_three_to_one_ratio :
    (∀ μ : Fin 4, mom4 μ μ μ μ = 12) ∧
    (∀ μ ν : Fin 4, μ ≠ ν → mom4 μ μ ν ν = 4) ∧
    12 = 3 * 4 := by
  decide

/-- Theorem 3: Exact vanishing of ALL 64 third-moment tensors Σ r_μ r_ν r_ρ = 0 (central symmetry)! -/
theorem d4_24_roots_third_moment_vanishes_all_64_tuples :
    ∀ μ ν ρ : Fin 4, d4Roots.foldl (fun acc r => acc + r μ * r ν * r ρ) 0 = 0 := by
  decide

end D4DiscreteDiscrete4DD4FourthMomentSpherical4DesignIsotropyBridge
