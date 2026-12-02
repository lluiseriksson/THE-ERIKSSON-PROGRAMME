/-
  FrontierLean/Bridges/D4DiscreteTopologicalChargeChernNumber2DTorusBridge.lean

  Flagship constructive bridge #156 (PR #424):
  Exact 2D Periodic Torus (`Z_2 × Z_2`) Discrete Lattice Topological Charge /
  First Chern Number Quantization & Gauge Invariance:
  - Defines an Abelian gauge field `A` on the 8 directed links of the periodic
    `2 × 2` 2-torus (`4` horizontal links, `4` vertical links) and its 4
    oriented plaquette curls `F_{00}, F_{10}, F_{01}, F_{11}`
  - Proves **Exact Closed-Torus Zero Total Curl**:
    `F_{00}(A) + F_{10}(A) + F_{01}(A) + F_{11}(A) = 0` identically for ALL
    periodic gauge fields `A` (exact 2D discrete Stokes / Gauss–Bonnet theorem!)
  - Proves **Exact Quantization & Gauge Invariance of the 2D Topological Charge**:
    with integer Dirac-string plaquette shifts `n_p ∈ Z` (`F_p^{phys} = F_p(A) + K * n_p`),
    the total topological flux `∑_p F_p^{phys} = K * (n_{00} + n_{10} + n_{01} + n_{11})`
    is STRICTLY QUANTIZED as an integer multiple of `K` (`2 π`) and completely
    invariant under ALL periodic gauge transformations `A ↦ A + d_0 φ`!

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`.
-/

namespace FrontierLean.Bridges.TopologicalCharge2DTorus

/-- Periodic `2 × 2` torus scalar gauge parameter `φ` on 4 vertices. -/
structure Torus0 where
  v00 : Int
  v10 : Int
  v01 : Int
  v11 : Int
deriving DecidableEq

/-- Periodic `2 × 2` torus gauge potential `A` on 8 directed edges:
    `ax_ij` goes `(i,j) -> (i+1 mod 2, j)`, `ay_ij` goes `(i,j) -> (i, j+1 mod 2)`. -/
structure Torus1 where
  ax00 : Int
  ax10 : Int
  ax01 : Int
  ax11 : Int
  ay00 : Int
  ay10 : Int
  ay01 : Int
  ay11 : Int
deriving DecidableEq

/-- Oriented plaquette field strengths on the 4 plaquettes of `Z_2 × Z_2`. -/
structure Torus2 where
  p00 : Int
  p10 : Int
  p01 : Int
  p11 : Int
deriving DecidableEq

/-- Periodic discrete gradient `d_0 φ` on `Z_2 × Z_2`. -/
def gradT2 (φ : Torus0) : Torus1 :=
  { ax00 := φ.v10 - φ.v00, ax10 := φ.v00 - φ.v10
    ax01 := φ.v11 - φ.v01, ax11 := φ.v01 - φ.v11
    ay00 := φ.v01 - φ.v00, ay10 := φ.v11 - φ.v10
    ay01 := φ.v00 - φ.v01, ay11 := φ.v10 - φ.v11 }

/-- Addition of periodic 1-cochains `A + B`. -/
def addT1 (A B : Torus1) : Torus1 :=
  { ax00 := A.ax00 + B.ax00, ax10 := A.ax10 + B.ax10
    ax01 := A.ax01 + B.ax01, ax11 := A.ax11 + B.ax11
    ay00 := A.ay00 + B.ay00, ay10 := A.ay10 + B.ay10
    ay01 := A.ay01 + B.ay01, ay11 := A.ay11 + B.ay11 }

/-- Exact oriented plaquette curl `F = d_1 A` on all 4 plaquettes of `Z_2 × Z_2`:
    `p_{ij} = ax_{i,j} + ay_{i+1,j} - ax_{i,j+1} - ay_{i,j}`. -/
def curlT2 (A : Torus1) : Torus2 :=
  { p00 := A.ax00 + A.ay10 - A.ax01 - A.ay00
    p10 := A.ax10 + A.ay00 - A.ax11 - A.ay10
    p01 := A.ax01 + A.ay11 - A.ax00 - A.ay01
    p11 := A.ax11 + A.ay01 - A.ax10 - A.ay11 }

/-- Total integrated flux `∑_{p ∈ Z_2^2} F_p`. -/
def totalFlux (F : Torus2) : Int :=
  F.p00 + F.p10 + F.p01 + F.p11

/-- **Exact 2D Periodic Torus Zero Total Curl Theorem (Discrete Stokes on `T^2`)**:
    for ANY periodic gauge potential `A` on `Z_2 × Z_2`,
    `∑_p (d_1 A)_p = 0` identically! -/
theorem torus2_total_curl_zero (A : Torus1) :
    totalFlux (curlT2 A) = 0 := by
  rcases A with ⟨ax00, ax10, ax01, ax11, ay00, ay10, ay01, ay11⟩
  simp only [totalFlux, curlT2]
  omega

/-- **Exact Plaquette Gauge Invariance on the Periodic 2-Torus**:
    `curlT2 (A + gradT2 φ) = curlT2 A` for ALL `A, φ`! -/
theorem torus2_plaquette_gauge_invariant (A : Torus1) (φ : Torus0) :
    curlT2 (addT1 A (gradT2 φ)) = curlT2 A := by
  rcases A with ⟨ax00, ax10, ax01, ax11, ay00, ay10, ay01, ay11⟩
  rcases φ with ⟨v00, v10, v01, v11⟩
  simp only [curlT2, addT1, gradT2, Torus2.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Exact Quantization & Gauge Invariance of the First Chern Number `Q ∈ Z`**:
    for ANY periodic gauge field `A`, ANY gauge transformation `φ`, ANY flux
    quantum `K` (`2 π`), and ANY integer Dirac-string plaquette numbers
    `n00, n10, n01, n11 : Int`, the total physical flux equals `K * (n00 + n10 + n01 + n11)`
    and is identically invariant under `A ↦ A + d_0 φ`! -/
theorem chern_number_quantized_and_gauge_invariant
    (A : Torus1) (φ : Torus0) (K n00 n10 n01 n11 : Int) :
    let F := curlT2 (addT1 A (gradT2 φ))
    (F.p00 + K * n00) + (F.p10 + K * n10) + (F.p01 + K * n01) + (F.p11 + K * n11) =
      K * (n00 + n10 + n01 + n11) := by
  dsimp only
  rw [torus2_plaquette_gauge_invariant A φ]
  have hz := torus2_total_curl_zero A
  unfold totalFlux at hz
  simp only [Int.mul_add]
  omega

#print axioms torus2_total_curl_zero
#print axioms torus2_plaquette_gauge_invariant
#print axioms chern_number_quantized_and_gauge_invariant

end FrontierLean.Bridges.TopologicalCharge2DTorus
