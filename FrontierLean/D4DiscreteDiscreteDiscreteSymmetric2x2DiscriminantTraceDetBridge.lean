/-
  D4DiscreteDiscreteDiscreteSymmetric2x2DiscriminantTraceDetBridge.lean
  Constructive Flagship Bridge #446 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Real Symmetric Matrix Eigenvalue Discriminant & PSD Bound:
  For EVERY symmetric matrix A = [[a, b], [b, c]] ∈ Sym_2(Z):
  - Exact non-negative discriminant: Tr(A)^2 - 4 det(A) = (a - c)^2 + 4 b^2 ≥ 0 (real eigenvalues guaranteed!),
  - Exact Frobenius-trace-det identity: Tr(A^2) = Tr(A)^2 - 2 det(A) = a^2 + 2 b^2 + c^2 ≥ 2 det(A),
  - Exact Sylvester PSD sufficiency: a ≥ 0 ∧ a*c ≥ b^2 ⟹ a*(a*x^2 + 2*b*x*y + c*y^2) ≥ 0 ∀ x, y ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteSymmetric2x2DiscriminantTraceDetBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal 2x2 symmetric discriminant SOS: (a+c)^2 - 4(ac - b^2) = (a-c)^2 + 4 b^2 ≥ 0! -/
theorem sym2_real_eigenvalue_discriminant_nonneg (a b c : Int) :
    (a + c) * (a + c) - 4 * (a * c - b * b) = (a - c) * (a - c) + 4 * (b * b) ∧
    4 * (a * c - b * b) ≤ (a + c) * (a + c) := by
  have hid : (a + c) * (a + c) - 4 * (a * c - b * b) = (a - c) * (a - c) + 4 * (b * b) := by grind
  refine ⟨hid, ?_⟩
  have h1 := sq_nonneg (a - c)
  have h2 := sq_nonneg b
  omega

/-- Theorem 2: Universal Frobenius-determinant bound 2 det(A) ≤ Tr(A^2) for EVERY symmetric A ∈ Sym_2(Z)! -/
theorem sym2_two_det_le_frobenius_sq (a b c : Int) :
    (a * a + 2 * b * b + c * c) - 2 * (a * c - b * b) = (a - c) * (a - c) + 4 * (b * b) ∧
    2 * (a * c - b * b) ≤ a * a + 2 * b * b + c * c := by
  have hid : (a * a + 2 * b * b + c * c) - 2 * (a * c - b * b) = (a - c) * (a - c) + 4 * (b * b) := by grind
  refine ⟨hid, ?_⟩
  have h1 := sq_nonneg (a - c)
  have h2 := sq_nonneg b
  omega

/-- Theorem 3: Universal Sylvester PSD completion-of-squares a * Q(x,y) = (a x + b y)^2 + (ac - b^2) y^2 ≥ 0! -/
theorem sym2_sylvester_psd_completion_of_squares (a b c x y : Int) (hd : b * b ≤ a * c) :
    a * (a * x * x + 2 * b * x * y + c * y * y) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) ∧
    0 ≤ a * (a * x * x + 2 * b * x * y + c * y * y) := by
  have hid : a * (a * x * x + 2 * b * x * y + c * y * y) =
      (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by grind
  refine ⟨hid, ?_⟩
  have h1 := sq_nonneg (a * x + b * y)
  have h2 := sq_nonneg y
  have h3 : 0 ≤ (a * c - b * b) * (y * y) := Int.mul_nonneg (by omega) h2
  omega

end D4DiscreteDiscreteDiscreteSymmetric2x2DiscriminantTraceDetBridge
