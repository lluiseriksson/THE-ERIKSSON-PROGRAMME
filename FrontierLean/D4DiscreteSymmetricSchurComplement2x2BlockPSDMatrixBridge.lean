/-
  D4DiscreteSymmetricSchurComplement2x2BlockPSDMatrixBridge.lean
  Constructive Flagship Bridge #315 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Symmetric Schur-Complement Quadratic-Form Completion & Monotonicity Bridge
  (Directly grounding YM-165 Overlapping-Patch Balaban Hessian Schur Complements):
  - Exact cleared-denominator Schur identity: a (a x^2 + 2 b x y + c y^2) = (a x + b y)^2 + (a c - b^2) y^2,
  - Exact positive-semidefiniteness (a > 0 ∧ a c ≥ b^2 ⟹ Q(x, y) ≥ 0 ∀ x, y ∈ Z),
  - Exact strict positive-definiteness (a > 0 ∧ a c > b^2 ∧ (x ≠ 0 ∨ y ≠ 0) ⟹ Q(x, y) > 0),
  - Exact diagonal-shift Schur-complement monotonicity (c ↦ c + δ with δ ≥ 0 increases det by a δ ≥ 0)!
-/

namespace D4DiscreteSymmetricSchurComplement2x2BlockPSDMatrixBridge

def quad2 (a b c x y : Int) : Int := a * x * x + 2 * b * x * y + c * y * y

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

private theorem sq_pos_of_ne_zero (a : Int) (ha : a ≠ 0) : 0 < a * a := by
  by_cases h : 0 < a
  · exact Int.mul_pos h h
  · have h2 : 0 < -a := by omega
    have h3 : 0 < (-a) * (-a) := Int.mul_pos h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact cleared-denominator Schur-complement identity
    a * Q(x, y) = (a x + b y)^2 + (a c - b^2) y^2 for ALL a, b, c, x, y ∈ Z! -/
theorem schur_complement_completion_identity (a b c x y : Int) :
    a * quad2 a b c x y = (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
  simp only [quad2]
  grind

/-- Theorem 2: Exact Sylvester / Schur-complement positive-semidefiniteness:
    a > 0 ∧ a c ≥ b^2 ⟹ Q(x, y) ≥ 0 for ALL x, y ∈ Z! -/
theorem schur_complement_psd (a b c x y : Int) (ha : 0 < a) (hdet : b * b ≤ a * c) :
    0 ≤ quad2 a b c x y := by
  have hid := schur_complement_completion_identity a b c x y
  have hs1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := sq_nonneg _
  have hs2 : 0 ≤ y * y := sq_nonneg y
  have hd : 0 ≤ a * c - b * b := by omega
  have hs3 : 0 ≤ (a * c - b * b) * (y * y) := Int.mul_nonneg hd hs2
  have hprod : 0 ≤ a * quad2 a b c x y := by omega
  by_cases hq : 0 ≤ quad2 a b c x y
  · exact hq
  · have hneg : 0 < -quad2 a b c x y := by omega
    have hbad : 0 < a * (-quad2 a b c x y) := Int.mul_pos ha hneg
    have hrew : a * (-quad2 a b c x y) = -(a * quad2 a b c x y) := by grind
    omega

/-- Theorem 3: Exact strict positive-definiteness:
    a > 0 ∧ a c > b^2 ∧ (x ≠ 0 ∨ y ≠ 0) ⟹ Q(x, y) > 0! -/
theorem schur_complement_strict_pd (a b c x y : Int)
    (ha : 0 < a) (hdet : b * b < a * c) (hnz : x ≠ 0 ∨ y ≠ 0) :
    0 < quad2 a b c x y := by
  have hid := schur_complement_completion_identity a b c x y
  have hs1 : 0 ≤ (a * x + b * y) * (a * x + b * y) := sq_nonneg _
  have hd : 0 < a * c - b * b := by omega
  have hprod : 0 < a * quad2 a b c x y := by
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by
        cases hnz with
        | inl h => exact h
        | inr h => exact absurd hy h
      have hax : a * x ≠ 0 := by
        intro hzero
        have h1 : a = 0 ∨ x = 0 := Int.mul_eq_zero.mp hzero
        cases h1 with
        | inl h0 => omega
        | inr h0 => exact hx h0
      have hpos : 0 < (a * x) * (a * x) := sq_pos_of_ne_zero (a * x) hax
      subst hy
      simp only [Int.mul_zero, Int.add_zero] at hid
      omega
    · have hy2 : 0 < y * y := sq_pos_of_ne_zero y hy
      have hpos : 0 < (a * c - b * b) * (y * y) := Int.mul_pos hd hy2
      omega
  by_cases hq : 0 < quad2 a b c x y
  · exact hq
  · have hle : 0 ≤ -quad2 a b c x y := by omega
    have hbad : 0 ≤ a * (-quad2 a b c x y) := Int.mul_nonneg (by omega) hle
    have hrew : a * (-quad2 a b c x y) = -(a * quad2 a b c x y) := by grind
    omega

/-- Theorem 4: Exact Schur-complement diagonal-perturbation monotonicity:
    shifting c ↦ c + δ with δ ≥ 0 and a > 0 increases the Schur determinant by a δ ≥ 0! -/
theorem schur_complement_diagonal_monotonicity (a b c δ : Int) (ha : 0 < a) (hδ : 0 ≤ δ) :
    a * (c + δ) - b * b = (a * c - b * b) + a * δ ∧
    a * c - b * b ≤ a * (c + δ) - b * b := by
  have hmul : 0 ≤ a * δ := Int.mul_nonneg (by omega) hδ
  have heq : a * (c + δ) - b * b = (a * c - b * b) + a * δ := by grind
  omega

end D4DiscreteSymmetricSchurComplement2x2BlockPSDMatrixBridge
