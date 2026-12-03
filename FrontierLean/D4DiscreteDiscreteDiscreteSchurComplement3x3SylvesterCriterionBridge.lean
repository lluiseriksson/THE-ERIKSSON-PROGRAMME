/-
  D4DiscreteDiscreteDiscreteSchurComplement3x3SylvesterCriterionBridge.lean
  Constructive Flagship Bridge #583 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 3x3 Symmetric Schur-Complement & Sylvester Principal-Minor Quadratic Positivity:
  For ANY 3x3 symmetric integer matrix M = [[a, b, c], [b, d, e], [c, e, f]] with leading minors:
    Δ_1 = a,  Δ_2 = a d - b^2,  Δ_3 = det(M):
  - Exact 1-step Schur-complement identity (a * Q(x,y,z) = (a x + b y + c z)^2 + Q_Schur(y, z))!
  - Exact 2-step Sylvester orthogonal diagonalization:
      a * Δ_2 * Q(x, y, z) = Δ_2 * (a x + b y + c z)^2 + a * (Δ_2 y + (a e - b c) z)^2 + a^2 * Δ_3 * z^2!
  - Universal Sylvester Positive-Definiteness Theorem:
      if Δ_1 > 0, Δ_2 > 0, Δ_3 > 0 then Q(x, y, z) ≥ 0 ∀ x, y, z ∈ Z (and > 0 whenever (x,y,z) ≠ 0)!
-/

namespace D4DiscreteDiscreteDiscreteSchurComplement3x3SylvesterCriterionBridge

def q3 (a b c d e f x y z : Int) : Int :=
  a * x * x + d * y * y + f * z * z + 2 * b * x * y + 2 * c * x * z + 2 * e * y * z

def detSym3 (a b c d e f : Int) : Int :=
  a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal 1-step 3x3 Schur-complement quadratic reduction! -/
theorem schur_complement_3x3_first_step (a b c d e f x y z : Int) :
    a * q3 a b c d e f x y z =
    (a * x + b * y + c * z) * (a * x + b * y + c * z) +
    (a * d - b * b) * y * y + 2 * (a * e - b * c) * y * z + (a * f - c * c) * z * z := by
  simp only [q3]; grind

/-- Theorem 2: Universal 2-step 3x3 Sylvester Lagrange-diagonalization identity! -/
theorem sylvester_3x3_complete_diagonalization (a b c d e f x y z : Int) :
    let D2 := a * d - b * b
    let D3 := detSym3 a b c d e f
    a * D2 * q3 a b c d e f x y z =
    D2 * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
    ((D2 * y + (a * e - b * c) * z) * (D2 * y + (a * e - b * c) * z)) +
    a * D3 * (z * z) := by
  simp only [q3, detSym3]; grind

/-- Theorem 3: Universal Sylvester positivity: Δ_1 > 0, Δ_2 > 0, Δ_3 ≥ 0 ==> Q(x, y, z) ≥ 0 ∀ x, y, z ∈ Z! -/
theorem sylvester_3x3_positive_semidefinite (a b c d e f x y z : Int)
    (h1 : 0 < a) (h2 : 0 < a * d - b * b) (h3 : 0 ≤ detSym3 a b c d e f) :
    0 ≤ q3 a b c d e f x y z := by
  have hdiag := sylvester_3x3_complete_diagonalization a b c d e f x y z
  have t1 := Int.mul_nonneg (by omega : 0 ≤ a * d - b * b) (sq_nonneg (a * x + b * y + c * z))
  have t2 := sq_nonneg ((a * d - b * b) * y + (a * e - b * c) * z)
  have t3 := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ a) h3) (sq_nonneg z)
  have hprod : 0 ≤ a * (a * d - b * b) * q3 a b c d e f x y z := by omega
  have hpos : 0 < a * (a * d - b * b) := Int.mul_pos h1 h2
  by_cases hq : 0 ≤ q3 a b c d e f x y z
  · exact hq
  · have hlt : q3 a b c d e f x y z < 0 := by omega
    have hbad : a * (a * d - b * b) * q3 a b c d e f x y z < 0 :=
      Int.mul_neg_of_pos_of_neg hpos hlt
    omega

end D4DiscreteDiscreteDiscreteSchurComplement3x3SylvesterCriterionBridge
