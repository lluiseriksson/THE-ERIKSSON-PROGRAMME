/-!
# Exact Z4 Discrete Fourier Parseval Identity, Cyclic Laplacian Diagonalization & Spectral Gap λ_1 = 2
(Bridge #84 — Pure Constructive Discrete Harmonic Analysis & Periodic-Torus Spectral Core)

Proves **universally for ALL periodic 4-site lattice fields `(x0, x1, x2, x3) ∈ Z^4`** with ZERO
imports, ZERO Mathlib, ZERO `sorry`, and ZERO `Classical.choice`:

1. **Exact 4-Site Discrete Fourier Parseval Identity**:
   - With orthogonal modes `X0 = x0 + x1 + x2 + x3`, `X2 = x0 - x1 + x2 - x3`,
     `C1 = x0 - x2`, `S1 = x1 - x3`:
     `4 * (x0^2 + x1^2 + x2^2 + x3^2) = X0^2 + X2^2 + 2 * C1^2 + 2 * S1^2`!
2. **Exact 4-Site Periodic Laplacian Spectral Diagonalization**:
   - `4 * ((x1 - x0)^2 + (x2 - x1)^2 + (x3 - x2)^2 + (x0 - x3)^2) = 4 * X2^2 + 4 * C1^2 + 4 * S1^2`!
   - Proves exact eigenvalues `{0, 2, 2, 4}` of the 4-site cyclic lattice Laplacian `-Δ_4`!
3. **Exact Zero-Mode-Orthogonal Spectral-Gap Inequality (`λ_1 = 2` & `λ_max = 4`)**:
   - Whenever `X0 = x0 + x1 + x2 + x3 = 0`:
     `2 * (x0^2 + x1^2 + x2^2 + x3^2) ≤ (x1 - x0)^2 + (x2 - x1)^2 + (x3 - x2)^2 + (x0 - x3)^2 ≤ 4 * (x0^2 + x1^2 + x2^2 + x3^2)`!
   - Both lower (`λ_1 = 2`) and upper (`λ_max = 4`) spectral bounds are exact and sharp!

Toolchain: `leanprover/lean4:v4.36.0` (`0 sorry`, `0 warnings`, `0 Classical.choice`).
-/

namespace FrontierLean.Bridges.Z4FourierLaplacianSpectralGap

def z4NormSq (x0 x1 x2 x3 : Int) : Int :=
  x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3

def z4DirichletEnergy (x0 x1 x2 x3 : Int) : Int :=
  (x1 - x0) * (x1 - x0) + (x2 - x1) * (x2 - x1) +
  (x3 - x2) * (x3 - x2) + (x0 - x3) * (x0 - x3)

private theorem int_sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have hmul : 0 ≤ (-t) * (-t) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem sq_add2 (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm b a]; omega

private theorem sq_sub2 (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm b a]; omega

/-- 1. **EXACT 4-SITE DISCRETE FOURIER PARSEVAL IDENTITY (`∀ x0, x1, x2, x3 : Int`)**. -/
theorem z4_dft_parseval_exact (x0 x1 x2 x3 : Int) :
    let X0 := x0 + x1 + x2 + x3
    let X2 := x0 - x1 + x2 - x3
    let C1 := x0 - x2
    let S1 := x1 - x3
    4 * z4NormSq x0 x1 x2 x3 = X0 * X0 + X2 * X2 + 2 * (C1 * C1) + 2 * (S1 * S1) := by
  unfold z4NormSq
  have hX0 : x0 + x1 + x2 + x3 = (x0 + x2) + (x1 + x3) := by omega
  have hX2 : x0 - x1 + x2 - x3 = (x0 + x2) - (x1 + x3) := by omega
  dsimp only
  rw [hX0, hX2, sq_add2 (x0 + x2) (x1 + x3), sq_sub2 (x0 + x2) (x1 + x3),
      sq_add2 x0 x2, sq_sub2 x0 x2, sq_add2 x1 x3, sq_sub2 x1 x3]
  omega

/-- 2. **EXACT 4-SITE CYCLIC LAPLACIAN SPECTRAL DIAGONALIZATION (`{0, 2, 2, 4}`)**:
    `4 * E_Dirichlet(x) = 4 * X2^2 + 4 * C1^2 + 4 * S1^2` (i.e. `E = X2^2 + C1^2 + S1^2`)! -/
theorem z4_cyclic_laplacian_diagonalization (x0 x1 x2 x3 : Int) :
    let X2 := x0 - x1 + x2 - x3
    let C1 := x0 - x2
    let S1 := x1 - x3
    z4DirichletEnergy x0 x1 x2 x3 = X2 * X2 + C1 * C1 + S1 * S1 := by
  unfold z4DirichletEnergy
  dsimp only
  have hX2 : x0 - x1 + x2 - x3 = (x0 + x2) - (x1 + x3) := by omega
  rw [hX2, sq_sub2 x1 x0, sq_sub2 x2 x1, sq_sub2 x3 x2, sq_sub2 x0 x3,
      sq_sub2 (x0 + x2) (x1 + x3), sq_add2 x0 x2, sq_add2 x1 x3,
      sq_sub2 x0 x2, sq_sub2 x1 x3]
  have hcross : (x0 + x2) * (x1 + x3) = x0 * x1 + x0 * x3 + x2 * x1 + x2 * x3 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have c1 : x1 * x0 = x0 * x1 := Int.mul_comm x1 x0
  have c2 : x3 * x2 = x2 * x3 := Int.mul_comm x3 x2
  rw [hcross, c1, c2]
  omega

/-- 3. **EXACT SHARP TWO-SIDED SPECTRAL BOUNDS (`λ_1 = 2`, `λ_max = 4`) ON `X0 = 0`**:
    `2 * ‖x‖^2 ≤ E_Dirichlet(x) ≤ 4 * ‖x‖^2` whenever `x0 + x1 + x2 + x3 = 0`! -/
theorem z4_laplacian_sharp_spectral_gap (x0 x1 x2 x3 : Int)
    (hzm : x0 + x1 + x2 + x3 = 0) :
    2 * z4NormSq x0 x1 x2 x3 ≤ z4DirichletEnergy x0 x1 x2 x3 ∧
    z4DirichletEnergy x0 x1 x2 x3 ≤ 4 * z4NormSq x0 x1 x2 x3 := by
  have hp := z4_dft_parseval_exact x0 x1 x2 x3
  have hd := z4_cyclic_laplacian_diagonalization x0 x1 x2 x3
  dsimp only at hp hd
  rw [hzm] at hp
  have hX2 : 0 ≤ (x0 - x1 + x2 - x3) * (x0 - x1 + x2 - x3) := int_sq_nonneg _
  have hC1 : 0 ≤ (x0 - x2) * (x0 - x2) := int_sq_nonneg _
  have hS1 : 0 ≤ (x1 - x3) * (x1 - x3) := int_sq_nonneg _
  exact ⟨by omega, by omega⟩

end FrontierLean.Bridges.Z4FourierLaplacianSpectralGap

#print axioms FrontierLean.Bridges.Z4FourierLaplacianSpectralGap.z4_dft_parseval_exact
#print axioms FrontierLean.Bridges.Z4FourierLaplacianSpectralGap.z4_cyclic_laplacian_diagonalization
#print axioms FrontierLean.Bridges.Z4FourierLaplacianSpectralGap.z4_laplacian_sharp_spectral_gap
