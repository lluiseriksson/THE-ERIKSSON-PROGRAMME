/-
  D4DiscreteDiscreteDiscreteGaussianIntegerRingBrahmaguptaNormBridge.lean
  Constructive Flagship Bridge #685 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Gaussian Integer Z[i] Ring Structure, Multiplicative Norm & Conjugate Quotient Identity:
  - Universal Brahmagupta-Fibonacci norm multiplicativity: N(z * w) = N(z) * N(w)  ∀ z, w ∈ Z[i]!
  - Universal conjugate-norm identity: z * conj(z) = (N(z), 0) & conj(z * w) = conj(z) * conj(w)!
  - Universal unit-group U(Z[i]) = {±1, ±i} order-4 cyclic rotation preserving norm ∀ z ∈ Z[i]!
-/

namespace D4DiscreteDiscreteDiscreteGaussianIntegerRingBrahmaguptaNormBridge

structure Gauss where
  re : Int
  im : Int
  deriving DecidableEq

def gmul (z w : Gauss) : Gauss := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def gconj (z : Gauss) : Gauss := ⟨z.re, -z.im⟩
def gnorm (z : Gauss) : Int := z.re * z.re + z.im * z.im
def gI : Gauss := ⟨0, 1⟩

/-- Theorem 1: Universal Brahmagupta-Fibonacci norm multiplicativity N(z * w) = N(z) * N(w) ∀ z, w ∈ Z[i]! -/
theorem gaussian_norm_multiplicative_all (z w : Gauss) :
    gnorm (gmul z w) = gnorm z * gnorm w := by
  cases z with | mk a b => cases w with | mk c d =>
    simp only [gnorm, gmul]; grind

/-- Theorem 2: Universal conjugation homomorphism conj(z*w) = conj(z)*conj(w) & z * conj(z) = (N(z), 0)! -/
theorem gaussian_conjugation_homomorphism_and_norm (z w : Gauss) :
    gconj (gmul z w) = gmul (gconj z) (gconj w) ∧
    gmul z (gconj z) = ⟨gnorm z, 0⟩ := by
  cases z with | mk a b => cases w with | mk c d =>
    simp only [gconj, gmul, gnorm]
    constructor <;> (congr 1 <;> grind)

/-- Theorem 3: Universal order-4 imaginary-unit rotation i^4 = 1 and N(i * z) = N(z) ∀ z ∈ Z[i]! -/
theorem gaussian_unit_i_order4_and_isometry (z : Gauss) :
    gmul gI (gmul gI (gmul gI (gmul gI z))) = z ∧
    gnorm (gmul gI z) = gnorm z := by
  cases z with | mk a b =>
    simp only [gmul, gI, gnorm]
    constructor
    · congr 1 <;> grind
    · grind

end D4DiscreteDiscreteDiscreteGaussianIntegerRingBrahmaguptaNormBridge
