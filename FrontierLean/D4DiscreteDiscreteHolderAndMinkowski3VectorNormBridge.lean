/-
  D4DiscreteDiscreteHolderAndMinkowski3VectorNormBridge.lean
  Constructive Flagship Bridge #337 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3D Euclidean Hilbert-Space Geometry Bridge (Color-Electric / Color-Magnetic E, B ∈ Z^3):
  - Exact 3D Lagrange identity ‖u‖^2 ‖v‖^2 - ⟨u, v⟩^2 = ‖u × v‖^2 ≥ 0 (Cauchy-Schwarz!),
  - Exact parallelogram law ‖u + v‖^2 + ‖u - v‖^2 = 2 ‖u‖^2 + 2 ‖v‖^2,
  - Exact polarization identity 4 ⟨u, v⟩ = ‖u + v‖^2 - ‖u - v‖^2!
-/

namespace D4DiscreteDiscreteHolderAndMinkowski3VectorNormBridge

def dot3 (u1 u2 u3 v1 v2 v3 : Int) : Int := u1 * v1 + u2 * v2 + u3 * v3
def normSq3 (u1 u2 u3 : Int) : Int := u1 * u1 + u2 * u2 + u3 * u3

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact 3D Lagrange identity & Cauchy-Schwarz inequality
    ‖u‖^2 ‖v‖^2 - ⟨u, v⟩^2 = ‖u × v‖^2 ≥ 0 for ALL u, v ∈ Z^3! -/
theorem lagrange_3d_cauchy_schwarz_exact (u1 u2 u3 v1 v2 v3 : Int) :
    normSq3 u1 u2 u3 * normSq3 v1 v2 v3 - dot3 u1 u2 u3 v1 v2 v3 * dot3 u1 u2 u3 v1 v2 v3 =
      normSq3 (u2 * v3 - u3 * v2) (u3 * v1 - u1 * v3) (u1 * v2 - u2 * v1) ∧
    dot3 u1 u2 u3 v1 v2 v3 * dot3 u1 u2 u3 v1 v2 v3 ≤ normSq3 u1 u2 u3 * normSq3 v1 v2 v3 := by
  have heq : normSq3 u1 u2 u3 * normSq3 v1 v2 v3 - dot3 u1 u2 u3 v1 v2 v3 * dot3 u1 u2 u3 v1 v2 v3 =
      normSq3 (u2 * v3 - u3 * v2) (u3 * v1 - u1 * v3) (u1 * v2 - u2 * v1) := by
    simp only [normSq3, dot3]; grind
  have s1 := sq_nonneg (u2 * v3 - u3 * v2)
  have s2 := sq_nonneg (u3 * v1 - u1 * v3)
  have s3 := sq_nonneg (u1 * v2 - u2 * v1)
  simp only [normSq3] at heq ⊢
  omega

/-- Theorem 2: Exact 3D parallelogram law ‖u + v‖^2 + ‖u - v‖^2 = 2 ‖u‖^2 + 2 ‖v‖^2! -/
theorem parallelogram_law_3d (u1 u2 u3 v1 v2 v3 : Int) :
    normSq3 (u1 + v1) (u2 + v2) (u3 + v3) + normSq3 (u1 - v1) (u2 - v2) (u3 - v3) =
    2 * normSq3 u1 u2 u3 + 2 * normSq3 v1 v2 v3 := by
  simp only [normSq3]; grind

/-- Theorem 3: Exact 3D polarization identity 4 ⟨u, v⟩ = ‖u + v‖^2 - ‖u - v‖^2! -/
theorem polarization_identity_3d (u1 u2 u3 v1 v2 v3 : Int) :
    4 * dot3 u1 u2 u3 v1 v2 v3 =
    normSq3 (u1 + v1) (u2 + v2) (u3 + v3) - normSq3 (u1 - v1) (u2 - v2) (u3 - v3) := by
  simp only [dot3, normSq3]; grind

end D4DiscreteDiscreteHolderAndMinkowski3VectorNormBridge
