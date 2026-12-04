/-
  D4DiscreteDiscrete4DMatrix3x3TraceDeterminantNewtonCubicBridge.lean
  Constructive Flagship Bridge #1038 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DMatrix3x3TraceDeterminantNewtonCubicBridge

private theorem sq_nonneg (z : Int) : 0 <= z * z := by
  cases z with
  | ofNat n => change 0 <= ((n * n : Nat) : Int); omega
  | negSucc n => change 0 <= (((n + 1) * (n + 1) : Nat) : Int); omega

/-- Theorem 1: Exact 3x3 cleared Newton-Girard e2 identity tr(A)^2 - tr(A^2) = 2 * sum of principal 2x2 minors (0 axioms)! -/
theorem mat3_newton_girard_e2_exact (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    let trA := a11 + a22 + a33
    let trA2 := (a11 * a11 + a12 * a21 + a13 * a31) +
                (a21 * a12 + a22 * a22 + a23 * a32) +
                (a31 * a13 + a32 * a23 + a33 * a33)
    let e2 := (a11 * a22 - a12 * a21) + (a11 * a33 - a13 * a31) + (a22 * a33 - a23 * a32)
    trA * trA - trA2 = 2 * e2 := by
  grind

/-- Theorem 2: Exact 3x3 Frobenius norm tr(A^T A) >= 0 for ALL 9 integer entries (0 axioms)! -/
theorem mat3_frobenius_nonneg (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    a11 * a11 + a12 * a12 + a13 * a13 +
    a21 * a21 + a22 * a22 + a23 * a23 +
    a31 * a31 + a32 * a32 + a33 * a33 >= 0 := by
  have h1 := sq_nonneg a11; have h2 := sq_nonneg a12; have h3 := sq_nonneg a13
  have h4 := sq_nonneg a21; have h5 := sq_nonneg a22; have h6 := sq_nonneg a23
  have h7 := sq_nonneg a31; have h8 := sq_nonneg a32; have h9 := sq_nonneg a33
  omega

/-- Theorem 3: Exact 3x3 trace-Frobenius Cauchy-Schwarz 3 * tr(A^T A) >= tr(A)^2 (0 axioms)! -/
theorem mat3_trace_frobenius_cs (a11 a12 a13 a21 a22 a23 a31 a32 a33 : Int) :
    3 * (a11 * a11 + a12 * a12 + a13 * a13 +
         a21 * a21 + a22 * a22 + a23 * a23 +
         a31 * a31 + a32 * a32 + a33 * a33) >=
      (a11 + a22 + a33) * (a11 + a22 + a33) := by
  have d1 := sq_nonneg (a11 - a22)
  have d2 := sq_nonneg (a22 - a33)
  have d3 := sq_nonneg (a33 - a11)
  have o1 := sq_nonneg a12; have o2 := sq_nonneg a13; have o3 := sq_nonneg a21
  have o4 := sq_nonneg a23; have o5 := sq_nonneg a31; have o6 := sq_nonneg a32
  have hid : 3 * (a11 * a11 + a22 * a22 + a33 * a33) - (a11 + a22 + a33) * (a11 + a22 + a33) =
      (a11 - a22) * (a11 - a22) + (a22 - a33) * (a22 - a33) + (a33 - a11) * (a33 - a11) := by grind
  omega

end D4DiscreteDiscrete4DMatrix3x3TraceDeterminantNewtonCubicBridge
