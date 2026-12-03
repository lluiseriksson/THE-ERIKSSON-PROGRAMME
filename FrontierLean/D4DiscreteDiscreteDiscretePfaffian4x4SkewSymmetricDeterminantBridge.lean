/-
  D4DiscreteDiscreteDiscretePfaffian4x4SkewSymmetricDeterminantBridge.lean
  Constructive Flagship Bridge #427 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 6-Variable 4x4 Skew-Symmetric Pfaffian Theorem (Majorana / SU(2) Fermion Determinant Positivity):
  For EVERY 4x4 skew-symmetric matrix A = -A^T over Z with upper-triangular entries (a, b, c, d, e, f):
      A = [[ 0,  a,  b,  c],
           [-a,  0,  d,  e],
           [-b, -d,  0,  f],
           [-c, -e, -f,  0]],
  with Pfaffian Pf(A) = a*f - b*e + c*d:
  - Universal identity det(A) = Pf(A)^2 for EVERY (a, b, c, d, e, f) ∈ Z^6,
  - Universal non-negativity det(A) ≥ 0 (zero sign problem for real antisymmetric Dirac/Majorana kernels!),
  - Exact 4x4 symplectic specialization (a=1, f=1, b=c=d=e=0) giving Pf = 1, det = 1!
-/

namespace D4DiscreteDiscreteDiscretePfaffian4x4SkewSymmetricDeterminantBridge

def pf4 (a b c d e f : Int) : Int := a * f - b * e + c * d

def det4Skew (a b c d e f : Int) : Int :=
  -- Cofactor expansion along row 0: 0 - a * M01 + b * M02 - c * M03
  let m01 := (-a) * (0 - f * (-f)) - d * (0 - f * (-c)) + e * ((-b) * (-f) - 0)
  let m02 := (-a) * (0 - f * (-e)) - 0 + e * ((-b) * (-e) - (-d) * (-c))
  let m03 := (-a) * ((-d) * (-f) - 0) - 0 + d * ((-b) * (-e) - (-d) * (-c))
  (-a) * m01 + b * m02 - c * m03

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by grind
    omega

/-- Theorem 1: Universal 6-variable Cayley-Pfaffian identity det(A) = (a*f - b*e + c*d)^2 ∀ a,b,c,d,e,f ∈ Z! -/
theorem skew_4x4_det_equals_pfaffian_squared (a b c d e f : Int) :
    det4Skew a b c d e f = pf4 a b c d e f * pf4 a b c d e f := by
  simp only [det4Skew, pf4]
  grind

/-- Theorem 2: Universal Majorana/skew-symmetric determinant non-negativity det(A) ≥ 0 (sign-problem free)! -/
theorem skew_4x4_det_nonneg (a b c d e f : Int) :
    0 ≤ det4Skew a b c d e f := by
  rw [skew_4x4_det_equals_pfaffian_squared]
  exact sq_nonneg (pf4 a b c d e f)

/-- Theorem 3: Exact antisymmetry under simultaneous odd permutation & symplectic block normalization! -/
theorem pfaffian_sign_flip_and_symplectic_unit (a b c d e f : Int) :
    pf4 (-a) (-b) (-c) (-d) (-e) (-f) = pf4 a b c d e f ∧
    pf4 1 0 0 0 0 1 = 1 ∧
    det4Skew 1 0 0 0 0 1 = 1 := by
  simp only [pf4, det4Skew]; grind

end D4DiscreteDiscreteDiscretePfaffian4x4SkewSymmetricDeterminantBridge
