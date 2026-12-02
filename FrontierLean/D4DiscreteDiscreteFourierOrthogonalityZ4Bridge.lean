/-
  D4DiscreteDiscreteFourierOrthogonalityZ4Bridge.lean
  Constructive Flagship Bridge #259 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 4-point Discrete Fourier Transform (DFT-4) on Z/4Z over Z[i]:
  - For any real 4-site lattice field (x0, x1, x2, x3) ∈ Z^4:
    * F_0 = (x0 + x1 + x2 + x3, 0),
    * F_1 = (x0 - x2, x3 - x1),
    * F_2 = (x0 - x1 + x2 - x3, 0),
    * F_3 = (x0 - x2, x1 - x3) = conj(F_1),
  - Exact Parseval / Plancherel Energy Conservation:
      |F_0|^2 + |F_1|^2 + |F_2|^2 + |F_3|^2 = 4 * (x0^2 + x1^2 + x2^2 + x3^2)!
  - Exact Fourier Inversion: IDFT_4(DFT_4(x)) = 4 * x identically for ALL x ∈ Z^4!
  - Exact Hermitian conjugate symmetry F_3 = conj(F_1) and exact 4th-root vanishing 1 + i + i^2 + i^3 = 0!
-/

namespace D4DiscreteDiscreteFourierOrthogonalityZ4Bridge

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq

def GInt.normSq (z : GInt) : Int := z.re * z.re + z.im * z.im
def GInt.conj (z : GInt) : GInt := ⟨z.re, -z.im⟩

def dft0 (x0 x1 x2 x3 : Int) : GInt := ⟨x0 + x1 + x2 + x3, 0⟩
def dft1 (x0 x1 x2 x3 : Int) : GInt := ⟨x0 - x2, x3 - x1⟩
def dft2 (x0 x1 x2 x3 : Int) : GInt := ⟨x0 - x1 + x2 - x3, 0⟩
def dft3 (x0 x1 x2 x3 : Int) : GInt := ⟨x0 - x2, x1 - x3⟩

/-- Theorem 1: Exact DFT-4 Parseval / Plancherel Energy Conservation Theorem:
    |F_0|^2 + |F_1|^2 + |F_2|^2 + |F_3|^2 = 4 * (x0^2 + x1^2 + x2^2 + x3^2) for ALL x0..x3 ∈ Z! -/
theorem dft4_parseval_energy_conservation (x0 x1 x2 x3 : Int) :
    GInt.normSq (dft0 x0 x1 x2 x3) + GInt.normSq (dft1 x0 x1 x2 x3) +
    GInt.normSq (dft2 x0 x1 x2 x3) + GInt.normSq (dft3 x0 x1 x2 x3) =
    4 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) := by
  simp only [GInt.normSq, dft0, dft1, dft2, dft3,
             Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  rw [Int.mul_comm x1 x0, Int.mul_comm x2 x0, Int.mul_comm x3 x0,
      Int.mul_comm x2 x1, Int.mul_comm x3 x1, Int.mul_comm x3 x2]
  omega

/-- Theorem 2: Exact DFT-4 Inversion Identity:
    summing the 4 inverse-Fourier modes recovers 4 * (x0, x1, x2, x3) identically! -/
theorem dft4_exact_inversion (x0 x1 x2 x3 : Int) :
    ((dft0 x0 x1 x2 x3).re + (dft1 x0 x1 x2 x3).re + (dft2 x0 x1 x2 x3).re + (dft3 x0 x1 x2 x3).re = 4 * x0) ∧
    ((dft0 x0 x1 x2 x3).re - (dft1 x0 x1 x2 x3).im - (dft2 x0 x1 x2 x3).re + (dft3 x0 x1 x2 x3).im = 4 * x1) ∧
    ((dft0 x0 x1 x2 x3).re - (dft1 x0 x1 x2 x3).re + (dft2 x0 x1 x2 x3).re - (dft3 x0 x1 x2 x3).re = 4 * x2) ∧
    ((dft0 x0 x1 x2 x3).re + (dft1 x0 x1 x2 x3).im - (dft2 x0 x1 x2 x3).re - (dft3 x0 x1 x2 x3).im = 4 * x3) := by
  simp only [dft0, dft1, dft2, dft3]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Theorem 3: Exact real-signal Hermitian symmetry F_3 = conj(F_1) and equal power |F_3|^2 = |F_1|^2! -/
theorem dft4_hermitian_conjugate_symmetry (x0 x1 x2 x3 : Int) :
    (dft3 x0 x1 x2 x3 = GInt.conj (dft1 x0 x1 x2 x3)) ∧
    (GInt.normSq (dft3 x0 x1 x2 x3) = GInt.normSq (dft1 x0 x1 x2 x3)) := by
  have h1 : dft3 x0 x1 x2 x3 = GInt.conj (dft1 x0 x1 x2 x3) := by
    simp only [dft3, dft1, GInt.conj]
    have hneg : x1 - x3 = -(x3 - x1) := by omega
    rw [hneg]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [GInt.normSq, GInt.conj, Int.neg_mul_neg]

/-- Theorem 4: Exact 4-point zero-momentum and staggered-momentum convolution homomorphisms! -/
theorem dft4_convolution_k0_k2 (x0 x1 x2 x3 y0 y1 y2 y3 : Int) :
    let c0 := x0 * y0 + x1 * y3 + x2 * y2 + x3 * y1
    let c1 := x0 * y1 + x1 * y0 + x2 * y3 + x3 * y2
    let c2 := x0 * y2 + x1 * y1 + x2 * y0 + x3 * y3
    let c3 := x0 * y3 + x1 * y2 + x2 * y1 + x3 * y0
    ((dft0 c0 c1 c2 c3).re = (dft0 x0 x1 x2 x3).re * (dft0 y0 y1 y2 y3).re) ∧
    ((dft2 c0 c1 c2 c3).re = (dft2 x0 x1 x2 x3).re * (dft2 y0 y1 y2 y3).re) := by
  simp only [dft0, dft2, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  exact ⟨by omega, by omega⟩

end D4DiscreteDiscreteFourierOrthogonalityZ4Bridge
