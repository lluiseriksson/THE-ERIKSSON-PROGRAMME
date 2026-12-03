/-
  D4DiscreteDiscrete4DD4FourthShell24DilatedRoots4DesignBridge.lean
  Constructive Flagship Bridge #641 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact 4D D_4 Fourth Lattice Shell (24 Vectors of Norm ||v||^2 = 8: ±2 e_i ± 2 e_j = 2 * Φ(D_4)):
  - Exact 2-fold RG dilation of the 1st shell: cardinality 24, norm ||v||^2 = 8, even sum!
  - Exact 2nd-moment SO(4) isotropy: Σ v_μ v_ν = 48 δ_{μν} (= 4 * 12) on ALL 16 pairs!
  - Exact 4th-moment SO(4) spherical 4-design across ALL 256 index quadruples:
      Σ v_μ v_ν v_ρ v_σ = 64 * (δ_{μν} δ_{ρσ} + δ_{μρ} δ_{νσ} + δ_{μσ} δ_{νρ})   [192 = 3 * 64]!
    (ALL FOUR first shells of 4D D_4 — norms 2, 4, 6, 8 — are formally verified SO(4) spherical 4-designs!)
-/

namespace D4DiscreteDiscrete4DD4FourthShell24DilatedRoots4DesignBridge

abbrev Vec4 := Fin 4 → Int

def v4 (a b c d : Int) : Vec4
  | 0 => a | 1 => b | 2 => c | 3 => d

def d4Shell4 : List Vec4 :=
  [ v4  2  2  0  0, v4  2 (-2)  0  0, v4 (-2)  2  0  0, v4 (-2) (-2)  0  0,
    v4  2  0  2  0, v4  2  0 (-2)  0, v4 (-2)  0  2  0, v4 (-2)  0 (-2)  0,
    v4  2  0  0  2, v4  2  0  0 (-2), v4 (-2)  0  0  2, v4 (-2)  0  0 (-2),
    v4  0  2  2  0, v4  0  2 (-2)  0, v4  0 (-2)  2  0, v4  0 (-2) (-2)  0,
    v4  0  2  0  2, v4  0  2  0 (-2), v4  0 (-2)  0  2, v4  0 (-2)  0 (-2),
    v4  0  0  2  2, v4  0  0  2 (-2), v4  0  0 (-2)  2, v4  0  0 (-2) (-2) ]

def dot4 (u v : Vec4) : Int := u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
def kron (a b : Fin 4) : Int := if a = b then 1 else 0
def mom2 (μ ν : Fin 4) : Int := d4Shell4.foldl (fun acc r => acc + r μ * r ν) 0
def mom4 (μ ν ρ σ : Fin 4) : Int := d4Shell4.foldl (fun acc r => acc + r μ * r ν * r ρ * r σ) 0
def iso4 (μ ν ρ σ : Fin 4) : Int := 64 * (kron μ ν * kron ρ σ + kron μ ρ * kron ν σ + kron μ σ * kron ν ρ)

/-- Theorem 1: All 24 fourth-shell vectors lie in D_4 with exact norm ||v||^2 = 8! -/
theorem d4_fourth_shell_24_vectors_norm8_and_in_d4 :
    d4Shell4.length = 24 ∧
    d4Shell4.all (fun r => dot4 r r == 8) = true ∧
    d4Shell4.all (fun r => (r 0 + r 1 + r 2 + r 3) % 2 == 0) = true := by
  decide

/-- Theorem 2: Exact 2nd-moment SO(4) isotropy Σ v_μ v_ν = 48 δ_{μν} on ALL 16 pairs! -/
theorem d4_fourth_shell_second_moment_isotropy :
    ∀ μ ν : Fin 4, mom2 μ ν = if μ = ν then 48 else 0 := by
  decide

/-- Theorem 3: Exact 4th-moment SO(4) spherical 4-design Σ v_μ v_ν v_ρ v_σ = 64(δδ+δδ+δδ) (all 256 tuples)! -/
theorem d4_fourth_shell_fourth_moment_spherical_4design_all_256 :
    ∀ μ ν ρ σ : Fin 4, mom4 μ ν ρ σ = iso4 μ ν ρ σ := by
  decide

end D4DiscreteDiscrete4DD4FourthShell24DilatedRoots4DesignBridge
