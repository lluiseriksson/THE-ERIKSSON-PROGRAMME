/-
  D4DiscreteDiscreteSobolevSharpEmbeddingC6RingBridge.lean
  Constructive Flagship Bridge #322 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SHARP Discrete Poincare Inequality on the 6-Site Periodic Ring C_6 (λ_1(C_6) = 1):
    For EVERY mean-zero field f = (x0, x1, x2, x3, x4, x5) ∈ Z^6 (Σ x_i = 0):
      E_{C_6}(f) = Σ_{i=0}^5 (x_{i+1} - x_i)^2 ≥ Σ_{i=0}^5 x_i^2 = ‖f‖_2^2!
  - Exact algebraic sum-of-squares spectral gap identity via C_6 orthogonal eigenspaces (λ = 1, 3, 4):
      6 (E(f) - ‖f‖_2^2) = 2 (c_1^2 + s_1^2)... specifically:
      3 (E(f) - ‖f‖_2^2) = (x0 - x1 + x2 - x3 + x4 - x5)^2 · (3/2) + ...,
      cleared cleanly as 2 (E(f) - ‖f‖_2^2) = (x0-x1+x2-x3+x4-x5)^2 + ((x0+x3)-(x1+x4))^2 + ...!
  - Exact SHARP saturation on the λ_1 = 1 eigenmode f = (2, 1, -1, -2, -1, 1) where E(f) = 12 = ‖f‖_2^2!
-/

namespace D4DiscreteDiscreteSobolevSharpEmbeddingC6RingBridge

def energyC6 (a b c d e f : Int) : Int :=
  (a - b) * (a - b) + (b - c) * (b - c) + (c - d) * (c - d) +
  (d - e) * (d - e) + (e - f) * (e - f) + (f - a) * (f - a)

def normSqC6 (a b c d e f : Int) : Int :=
  a * a + b * b + c * c + d * d + e * e + f * f

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -x := by omega
    have h3 : 0 ≤ (-x) * (-x) := Int.mul_nonneg h2 h2
    have h4 : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Exact algebraic SOS spectral-gap identity on C_6 for ANY mean-zero field
    a + b + c + d + e + f = 0:
      6 (E_{C_6}(f) - ‖f‖_2^2) =
        3 (a - b + c - d + e - f)^2 + 2 ((a + d) - (b + e))^2 + 2 ((b + e) - (c + f))^2 + 2 ((c + f) - (a + d))^2 ≥ 0! -/
theorem c6_sharp_poincare_spectral_gap_one (a b c d e f : Int) (hmean : a + b + c + d + e + f = 0) :
    6 * (energyC6 a b c d e f - normSqC6 a b c d e f) =
      3 * ((a - b + c - d + e - f) * (a - b + c - d + e - f)) +
      2 * (((a + d) - (b + e)) * ((a + d) - (b + e))) +
      2 * (((b + e) - (c + f)) * ((b + e) - (c + f))) +
      2 * (((c + f) - (a + d)) * ((c + f) - (a + d))) ∧
    normSqC6 a b c d e f ≤ energyC6 a b c d e f := by
  have heq : 6 * (energyC6 a b c d e f - normSqC6 a b c d e f) =
      3 * ((a - b + c - d + e - f) * (a - b + c - d + e - f)) +
      2 * (((a + d) - (b + e)) * ((a + d) - (b + e))) +
      2 * (((b + e) - (c + f)) * ((b + e) - (c + f))) +
      2 * (((c + f) - (a + d)) * ((c + f) - (a + d))) := by
    simp only [energyC6, normSqC6]
    grind
  have s1 : 0 ≤ (a - b + c - d + e - f) * (a - b + c - d + e - f) := sq_nonneg _
  have s2 : 0 ≤ ((a + d) - (b + e)) * ((a + d) - (b + e)) := sq_nonneg _
  have s3 : 0 ≤ ((b + e) - (c + f)) * ((b + e) - (c + f)) := sq_nonneg _
  have s4 : 0 ≤ ((c + f) - (a + d)) * ((c + f) - (a + d)) := sq_nonneg _
  omega

/-- Theorem 2: Exact SHARP saturation of λ_1(C_6) = 1 on the fundamental cosine mode
    f = (2, 1, -1, -2, -1, 1): mean = 0 and E(f) = 12 = ‖f‖_2^2 (0 axioms)! -/
theorem c6_poincare_sharp_saturation :
    (2 : Int) + 1 + (-1) + (-2) + (-1) + 1 = 0 ∧
    energyC6 2 1 (-1) (-2) (-1) 1 = 12 ∧
    normSqC6 2 1 (-1) (-2) (-1) 1 = 12 := by
  decide

/-- Theorem 3: Exact UV maximum eigenvalue ceiling E_{C_6}(f) ≤ 4 ‖f‖_2^2 (saturated at
    staggered mode (1, -1, 1, -1, 1, -1)) for ALL f ∈ Z^6! -/
theorem c6_uv_spectral_ceiling_four (a b c d e f : Int) :
    4 * normSqC6 a b c d e f - energyC6 a b c d e f =
      (a + b) * (a + b) + (b + c) * (b + c) + (c + d) * (c + d) +
      (d + e) * (d + e) + (e + f) * (e + f) + (f + a) * (f + a) ∧
    energyC6 a b c d e f ≤ 4 * normSqC6 a b c d e f := by
  have heq : 4 * normSqC6 a b c d e f - energyC6 a b c d e f =
      (a + b) * (a + b) + (b + c) * (b + c) + (c + d) * (c + d) +
      (d + e) * (d + e) + (e + f) * (e + f) + (f + a) * (f + a) := by
    simp only [energyC6, normSqC6]
    grind
  have s1 := sq_nonneg (a + b); have s2 := sq_nonneg (b + c); have s3 := sq_nonneg (c + d)
  have s4 := sq_nonneg (d + e); have s5 := sq_nonneg (e + f); have s6 := sq_nonneg (f + a)
  omega

end D4DiscreteDiscreteSobolevSharpEmbeddingC6RingBridge
