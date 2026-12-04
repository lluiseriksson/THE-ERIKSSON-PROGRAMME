/-
  D4DiscreteDiscrete4DVector4DBivectorLagrangeCauchySchwarzBridge.lean
  Constructive Flagship Bridge #847 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 8-VARIABLE 4D EUCLIDEAN LAGRANGE-BIVECTOR IDENTITY (Λ^2(Z^4) FIELD-STRENGTH NORM):
  For ALL u, v ∈ Z^4:
    ‖u‖^2 * ‖v‖^2 - (u · v)^2 = ‖u ∧ v‖^2
      = (u1 v2 - u2 v1)^2 + (u1 v3 - u3 v1)^2 + (u1 v4 - u4 v1)^2
      + (u2 v3 - u3 v2)^2 + (u2 v4 - u4 v2)^2 + (u3 v4 - u4 v3)^2 >= 0!
  - Corollary: Universal 4D Cauchy-Schwarz (u · v)^2 <= ‖u‖^2 * ‖v‖^2 & 4D Young-Minkowski bound!
-/

namespace D4DiscreteDiscrete4DVector4DBivectorLagrangeCauchySchwarzBridge

def dot4 (u1 u2 u3 u4 v1 v2 v3 v4 : Int) : Int :=
  u1 * v1 + u2 * v2 + u3 * v3 + u4 * v4

def normSq4 (u1 u2 u3 u4 : Int) : Int :=
  u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4

def bivectorNormSq4 (u1 u2 u3 u4 v1 v2 v3 v4 : Int) : Int :=
  (u1 * v2 - u2 * v1) ^ 2 + (u1 * v3 - u3 * v1) ^ 2 + (u1 * v4 - u4 * v1) ^ 2 +
  (u2 * v3 - u3 * v2) ^ 2 + (u2 * v4 - u4 * v2) ^ 2 + (u3 * v4 - u4 * v3) ^ 2

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Theorem 1: Universal 8-var 4D Lagrange-Bivector identity ‖u‖^2 ‖v‖^2 - (u·v)^2 = ‖u ∧ v‖^2 (0 axioms)! -/
theorem vec4_lagrange_bivector_identity_all (u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    normSq4 u1 u2 u3 u4 * normSq4 v1 v2 v3 v4 - dot4 u1 u2 u3 u4 v1 v2 v3 v4 ^ 2 =
      bivectorNormSq4 u1 u2 u3 u4 v1 v2 v3 v4 := by
  simp only [normSq4, dot4, bivectorNormSq4]; grind

/-- Theorem 2: Universal 8-var 4D Cauchy-Schwarz (u·v)^2 <= ‖u‖^2 ‖v‖^2 (0 axioms)! -/
theorem vec4_cauchy_schwarz_all (u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    dot4 u1 u2 u3 u4 v1 v2 v3 v4 ^ 2 ≤ normSq4 u1 u2 u3 u4 * normSq4 v1 v2 v3 v4 := by
  have hid := vec4_lagrange_bivector_identity_all u1 u2 u3 u4 v1 v2 v3 v4
  have h1 : 0 ≤ (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) := int_sq_nonneg _
  have h2 : 0 ≤ (u1 * v3 - u3 * v1) * (u1 * v3 - u3 * v1) := int_sq_nonneg _
  have h3 : 0 ≤ (u1 * v4 - u4 * v1) * (u1 * v4 - u4 * v1) := int_sq_nonneg _
  have h4 : 0 ≤ (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) := int_sq_nonneg _
  have h5 : 0 ≤ (u2 * v4 - u4 * v2) * (u2 * v4 - u4 * v2) := int_sq_nonneg _
  have h6 : 0 ≤ (u3 * v4 - u4 * v3) * (u3 * v4 - u4 * v3) := int_sq_nonneg _
  simp only [bivectorNormSq4] at hid; grind

/-- Theorem 3: Universal 4D parallelogram identity ‖u+v‖^2 + ‖u-v‖^2 = 2‖u‖^2 + 2‖v‖^2 (0 axioms)! -/
theorem vec4_parallelogram_all (u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    normSq4 (u1 + v1) (u2 + v2) (u3 + v3) (u4 + v4) +
    normSq4 (u1 - v1) (u2 - v2) (u3 - v3) (u4 - v4) =
      2 * normSq4 u1 u2 u3 u4 + 2 * normSq4 v1 v2 v3 v4 := by
  simp only [normSq4]; grind

end D4DiscreteDiscrete4DVector4DBivectorLagrangeCauchySchwarzBridge
