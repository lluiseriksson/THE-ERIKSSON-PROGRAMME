/-
  D4DiscreteDiscreteDiscreteSymmetric2x2FrobeniusDiscriminantBridge.lean
  Constructive Flagship Bridge #623 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 3-Variable 2x2 Real Symmetric Matrix Spectral Discriminant & Frobenius Identities:
  For ANY symmetric M = [[a, b], [b, d]] ∈ Sym_2(Z):
  - Exact discriminant identity: Δ(M) = (Tr M)^2 - 4 det(M) = (a - d)^2 + 4 b^2 ≥ 0 (ALWAYS real spectrum!),
  - Exact Frobenius decomposition: 2 ||M||_F^2 = 2*(a^2 + 2 b^2 + d^2) = (Tr M)^2 + Δ(M)!
  - Universal determinant upper bound: 4 * det(M) ≤ (Tr M)^2 & Frobenius bound (Tr M)^2 ≤ 2 ||M||_F^2!
-/

namespace D4DiscreteDiscreteDiscreteSymmetric2x2FrobeniusDiscriminantBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x); grind

/-- Theorem 1: Universal 2x2 symmetric spectral discriminant Δ = (a-d)^2 + 4 b^2 ≥ 0 (always real eigenvalues)! -/
theorem sym2x2_discriminant_nonneg_real_spectrum (a b d : Int) :
    (a + d) * (a + d) - 4 * (a * d - b * b) = (a - d) * (a - d) + 4 * (b * b) ∧
    4 * (a * d - b * b) ≤ (a + d) * (a + d) := by
  have hid : (a + d) * (a + d) - 4 * (a * d - b * b) = (a - d) * (a - d) + 4 * (b * b) := by grind
  have s1 := sq_nonneg (a - d)
  have s2 := sq_nonneg b
  exact ⟨hid, by omega⟩

/-- Theorem 2: Universal Frobenius-discriminant decomposition 2 ||M||_F^2 = (Tr M)^2 + Δ(M)! -/
theorem sym2x2_frobenius_discriminant_identity (a b d : Int) :
    2 * (a * a + 2 * b * b + d * d) =
    (a + d) * (a + d) + ((a - d) * (a - d) + 4 * (b * b)) := by
  grind

/-- Theorem 3: Universal trace-Frobenius bound (Tr M)^2 ≤ 2 ||M||_F^2 & det bound 2 |det M| ≤ ||M||_F^2! -/
theorem sym2x2_trace_and_det_frobenius_bounds (a b d : Int) :
    (a + d) * (a + d) ≤ 2 * (a * a + 2 * b * b + d * d) ∧
    2 * (a * d - b * b) ≤ a * a + 2 * b * b + d * d ∧
    -(a * a + 2 * b * b + d * d) ≤ 2 * (a * d - b * b) := by
  have s1 := sq_nonneg (a - d)
  have s2 := sq_nonneg (a + d)
  have s3 := sq_nonneg b
  have h1 : 2 * (a * a + 2 * b * b + d * d) - (a + d) * (a + d) = (a - d) * (a - d) + 4 * (b * b) := by grind
  have h2 : (a * a + 2 * b * b + d * d) - 2 * (a * d - b * b) = (a - d) * (a - d) + 4 * (b * b) := by grind
  have h3 : (a * a + 2 * b * b + d * d) + 2 * (a * d - b * b) = (a + d) * (a + d) := by grind
  refine ⟨by omega, by omega, by omega⟩

end D4DiscreteDiscreteDiscreteSymmetric2x2FrobeniusDiscriminantBridge
