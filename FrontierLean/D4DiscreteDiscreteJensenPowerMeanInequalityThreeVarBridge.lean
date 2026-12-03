/-
  D4DiscreteDiscreteJensenPowerMeanInequalityThreeVarBridge.lean
  Constructive Flagship Bridge #328 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3-Variable Symmetric Inequality Suite (Lattice Spectral Moments & SU(3) Eigenvalue Bounds):
  - Exact 3-variable QM-AM deficit: 3(a^2+b^2+c^2) - (a+b+c)^2 = (a-b)^2 + (b-c)^2 + (c-a)^2 ≥ 0,
  - Exact 3-variable cyclic-product deficit: 2(a^2+b^2+c^2 - ab - bc - ca) = (a-b)^2 + (b-c)^2 + (c-a)^2 ≥ 0,
  - Exact 3-variable SCHUR DEGREE-3 INEQUALITY:
    a(a-b)(a-c) + b(b-c)(b-a) + c(c-a)(c-b) ≥ 0 for ALL a, b, c ≥ 0!
-/

namespace D4DiscreteDiscreteJensenPowerMeanInequalityThreeVarBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact 3-variable QM-AM SOS identity & inequality for ALL a, b, c ∈ Z! -/
theorem three_var_qm_am_exact (a b c : Int) :
    3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) ∧
    (a + b + c) * (a + b + c) ≤ 3 * (a * a + b * b + c * c) := by
  have heq : 3 * (a * a + b * b + c * c) - (a + b + c) * (a + b + c) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by grind
  have s1 := sq_nonneg (a - b); have s2 := sq_nonneg (b - c); have s3 := sq_nonneg (c - a)
  omega

/-- Theorem 2: Exact 3-variable cyclic inequality a^2 + b^2 + c^2 ≥ ab + bc + ca for ALL a, b, c ∈ Z! -/
theorem three_var_cyclic_product_bound (a b c : Int) :
    2 * (a * a + b * b + c * c - a * b - b * c - c * a) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) ∧
    a * b + b * c + c * a ≤ a * a + b * b + c * c := by
  have heq : 2 * (a * a + b * b + c * c - a * b - b * c - c * a) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by grind
  have s1 := sq_nonneg (a - b); have s2 := sq_nonneg (b - c); have s3 := sq_nonneg (c - a)
  omega

private theorem schur_ordered (x y z : Int) (hz : 0 ≤ z) (hyz : z ≤ y) (hxy : y ≤ x) :
    0 ≤ x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) := by
  have hrew : x * (x - y) * (x - z) + y * (y - z) * (y - x) + z * (z - x) * (z - y) =
      (x - y) * (x * (x - z) - y * (y - z)) + z * ((x - z) * (y - z)) := by grind
  have h1 : 0 ≤ x - y := by omega
  have h2 : 0 ≤ x - z := by omega
  have h3 : 0 ≤ y - z := by omega
  have h4 : x * (x - z) - y * (y - z) = (x - y) * (x + y - z) := by grind
  have h5 : 0 ≤ x + y - z := by omega
  have h6 : 0 ≤ (x - y) * (x + y - z) := Int.mul_nonneg h1 h5
  have h7 : 0 ≤ (x - y) * ((x - y) * (x + y - z)) := Int.mul_nonneg h1 h6
  have h8 : 0 ≤ (x - z) * (y - z) := Int.mul_nonneg h2 h3
  have h9 : 0 ≤ z * ((x - z) * (y - z)) := Int.mul_nonneg hz h8
  rw [hrew, h4]
  omega

/-- Theorem 3: Exact 3-variable SCHUR DEGREE-3 INEQUALITY for ALL non-negative a, b, c ≥ 0! -/
theorem three_var_schur_degree3_inequality (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by
  by_cases hab : b ≤ a
  · by_cases hbc : c ≤ b
    · exact schur_ordered a b c hc hbc hab
    · by_cases hac : c ≤ a
      · have h := schur_ordered a c b hb (by omega) hac
        have heq : a * (a - c) * (a - b) + c * (c - b) * (c - a) + b * (b - a) * (b - c) =
                   a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by grind
        omega
      · have h := schur_ordered c a b hb hab (by omega)
        have heq : c * (c - a) * (c - b) + a * (a - b) * (a - c) + b * (b - c) * (b - a) =
                   a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by grind
        omega
  · by_cases hac : c ≤ a
    · have h := schur_ordered b a c hc hac (by omega)
      have heq : b * (b - a) * (b - c) + a * (a - c) * (a - b) + c * (c - b) * (c - a) =
                 a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by grind
      omega
    · by_cases hbc : c ≤ b
      · have h := schur_ordered b c a ha (by omega) hbc
        have heq : b * (b - c) * (b - a) + c * (c - a) * (c - b) + a * (a - b) * (a - c) =
                   a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by grind
        omega
      · have h := schur_ordered c b a ha (by omega) (by omega)
        have heq : c * (c - b) * (c - a) + b * (b - a) * (b - c) + a * (a - c) * (a - b) =
                   a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) := by grind
        omega

end D4DiscreteDiscreteJensenPowerMeanInequalityThreeVarBridge
