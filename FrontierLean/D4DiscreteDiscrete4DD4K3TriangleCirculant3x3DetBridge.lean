/-
  D4DiscreteDiscrete4DD4K3TriangleCirculant3x3DetBridge.lean
  Constructive Flagship Bridge #478 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3x3 Circulant Determinant (Z_3 Fourier Diagonalization on a 4D D_4 Triangular Plaquette K_3!):
  For EVERY 3x3 circulant matrix C(a, b, c) = [[a, b, c], [c, a, b], [b, c, a]]:
  - Exact Z_3-Fourier factorization:
      det C(a, b, c) = a^3 + b^3 + c^3 - 3 a b c
                     = (a + b + c) * (a^2 + b^2 + c^2 - a b - b c - c a),
  - Exact doubled SOS factor: 2(a^2 + b^2 + c^2 - ab - bc - ca) = (a - b)^2 + (b - c)^2 + (c - a)^2 ≥ 0,
  - Exact massive K_3 Laplacian determinant: det(m I_3 + L(K_3)) = m * (m + 3)^2 (eigenvalues {0, 3, 3}!)!
-/

namespace D4DiscreteDiscrete4DD4K3TriangleCirculant3x3DetBridge

def detCirc3 (a b c : Int) : Int :=
  a * (a * a - b * c) - b * (c * a - b * b) + c * (c * c - a * b)

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal 3x3 circulant Z_3-Fourier determinant det C(a,b,c) = (a+b+c)(a^2+b^2+c^2-ab-bc-ca)! -/
theorem circulant_3x3_fourier_determinant (a b c : Int) :
    detCirc3 a b c = a * a * a + b * b * b + c * c * c - 3 * (a * b * c) ∧
    detCirc3 a b c = (a + b + c) * (a * a + b * b + c * c - a * b - b * c - c * a) := by
  simp only [detCirc3]; grind

/-- Theorem 2: Exact K_3 massive triangle Laplacian determinant det(m I_3 + L(K_3)) = m * (m + 3)^2 ∀ m ∈ Z! -/
theorem k3_triangle_massive_laplacian_det (m : Int) :
    detCirc3 (m + 2) (-1) (-1) = m * ((m + 3) * (m + 3)) := by
  simp only [detCirc3]; grind

/-- Theorem 3: Exact sign-preserving SOS: a + b + c ≥ 0 ⟹ det C(a, b, c) ≥ 0 (non-negative Z_3 spectrum)! -/
theorem circulant_3x3_det_nonneg_of_sum_nonneg (a b c : Int) (hsum : 0 ≤ a + b + c) :
    0 ≤ detCirc3 a b c := by
  have h2 : 2 * detCirc3 a b c =
      (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
    simp only [detCirc3]; grind
  have hs1 := sq_nonneg (a - b)
  have hs2 := sq_nonneg (b - c)
  have hs3 := sq_nonneg (c - a)
  have hprod : 0 ≤ (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) :=
    Int.mul_nonneg hsum (by omega)
  omega

end D4DiscreteDiscrete4DD4K3TriangleCirculant3x3DetBridge
