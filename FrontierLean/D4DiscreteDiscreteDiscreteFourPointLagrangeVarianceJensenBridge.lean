/-
  D4DiscreteDiscreteDiscreteFourPointLagrangeVarianceJensenBridge.lean
  Constructive Flagship Bridge #528 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-Point Discrete Variance / Jensen Convexity & 4D Cauchy-Schwarz Identities:
  For ANY four integers (a, b, c, d) (e.g. 4 link variables around a plaquette or 4 components of a D_4 vector):
  - Exact 4-point Lagrange variance identity:
      4 * (a^2 + b^2 + c^2 + d^2) - (a + b + c + d)^2
        = (a - b)^2 + (a - c)^2 + (a - d)^2 + (b - c)^2 + (b - d)^2 + (c - d)^2 ≥ 0!
  - Exact 4D Cauchy-Schwarz via 6-term Lagrange identity:
      (a^2+b^2+c^2+d^2)(x^2+y^2+z^2+w^2) - (ax+by+cz+dw)^2
        = (ay-bx)^2 + (az-cx)^2 + (aw-dx)^2 + (bz-cy)^2 + (bw-dz)^2 + (cw-dz)^2 ≥ 0!
  - Exact 4-point quadratic mean >= arithmetic mean bound: (a+b+c+d)^2 ≤ 4 (a^2+b^2+c^2+d^2)!
-/

namespace D4DiscreteDiscreteDiscreteFourPointLagrangeVarianceJensenBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact 4-point Lagrange variance decomposition = sum of all 6 pairwise squared differences! -/
theorem four_point_lagrange_variance_identity (a b c d : Int) :
    4 * (a * a + b * b + c * c + d * d) - (a + b + c + d) * (a + b + c + d) =
    (a - b) * (a - b) + (a - c) * (a - c) + (a - d) * (a - d) +
    (b - c) * (b - c) + (b - d) * (b - d) + (c - d) * (c - d) := by
  grind

/-- Theorem 2: Universal 4-point discrete Jensen inequality (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2)! -/
theorem four_point_jensen_quadratic_bound (a b c d : Int) :
    (a + b + c + d) * (a + b + c + d) ≤ 4 * (a * a + b * b + c * c + d * d) := by
  have hid := four_point_lagrange_variance_identity a b c d
  have h1 := sq_nonneg (a - b)
  have h2 := sq_nonneg (a - c)
  have h3 := sq_nonneg (a - d)
  have h4 := sq_nonneg (b - c)
  have h5 := sq_nonneg (b - d)
  have h6 := sq_nonneg (c - d)
  omega

/-- Theorem 3: Universal 4D Cauchy-Schwarz inequality via exact 6-term bivector Lagrange norm! -/
theorem four_d_cauchy_schwarz_lagrange_identity (a b c d x y z w : Int) :
    (a * x + b * y + c * z + d * w) * (a * x + b * y + c * z + d * w) ≤
    (a * a + b * b + c * c + d * d) * (x * x + y * y + z * z + w * w) := by
  have hid :
      (a * a + b * b + c * c + d * d) * (x * x + y * y + z * z + w * w) -
      (a * x + b * y + c * z + d * w) * (a * x + b * y + c * z + d * w) =
      (a * y - b * x) * (a * y - b * x) + (a * z - c * x) * (a * z - c * x) +
      (a * w - d * x) * (a * w - d * x) + (b * z - c * y) * (b * z - c * y) +
      (b * w - d * y) * (b * w - d * y) + (c * w - d * z) * (c * w - d * z) := by
    grind
  have h1 := sq_nonneg (a * y - b * x)
  have h2 := sq_nonneg (a * z - c * x)
  have h3 := sq_nonneg (a * w - d * x)
  have h4 := sq_nonneg (b * z - c * y)
  have h5 := sq_nonneg (b * w - d * y)
  have h6 := sq_nonneg (c * w - d * z)
  omega

end D4DiscreteDiscreteDiscreteFourPointLagrangeVarianceJensenBridge
