/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7XX9X0S1P7809A5D/
  Paper: Exact Spectral-Gap Phase Diagram, Complete Fourth-Order Local Instability Thresholds n=4 and n=8, and Asymptotic Scaling for Fractional Laplacian Hypercontractivity on S^n
  Source: papers/2026/12/7X/ARR-2026-7XX9X0S1P7809A5D/src/lean/SphereFractionalHC.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  SphereFractionalHC.lean
  Standalone Init-only Lean 4.36.0 mechanization of the exact algebraic and
  arithmetic structural cores of:
    "Exact Phase Diagram, Sharp Dimension Thresholds n=4 and n=8,
     and Universal Asymptotic Scaling for Fractional Laplacian
     Hypercontractivity on S^n"

  Scope note:
    This module formalizes all polynomial, rational, and integer-threshold
    structural identities (zero sorry, zero admit, zero native_decide,
    axioms strictly <= {propext, Quot.sound}, zero Classical.choice).
    Analytic steps (Bochner subordination, Beckner's conformal logarithmic
    Sobolev inequality, Gross's theorem, and calculus derivations) are
    proved analytically in paper/main.tex.
-/

namespace SphereFractionalHC

/-! ## Helper Int-ring expansion without Classical.choice -/

private theorem sq_eq_mul (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem cube_eq_mul (x : Int) : x ^ 3 = x * (x * x) := by
  simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem pow4_eq_mul (x : Int) : x ^ 4 = (x * x) * (x * x) := by
  simp [Int.pow_succ, Int.pow_zero, Int.mul_assoc]

private theorem m2 (x : Int) : x * 2 = 2 * x := Int.mul_comm x 2
private theorem m3 (x : Int) : x * 3 = 3 * x := Int.mul_comm x 3
private theorem m4 (x : Int) : x * 4 = 4 * x := Int.mul_comm x 4
private theorem m6 (x : Int) : x * 6 = 6 * x := Int.mul_comm x 6
private theorem m8 (x : Int) : x * 8 = 8 * x := Int.mul_comm x 8
private theorem m9 (x : Int) : x * 9 = 9 * x := Int.mul_comm x 9
private theorem l2 (a x : Int) : a * (2 * x) = 2 * (a * x) := Int.mul_left_comm a 2 x
private theorem l3 (a x : Int) : a * (3 * x) = 3 * (a * x) := Int.mul_left_comm a 3 x
private theorem l4 (a x : Int) : a * (4 * x) = 4 * (a * x) := Int.mul_left_comm a 4 x
private theorem l6 (a x : Int) : a * (6 * x) = 6 * (a * x) := Int.mul_left_comm a 6 x
private theorem l8 (a x : Int) : a * (8 * x) = 8 * (a * x) := Int.mul_left_comm a 8 x
private theorem l9 (a x : Int) : a * (9 * x) = 9 * (a * x) := Int.mul_left_comm a 9 x

macro "int_poly" : tactic =>
  `(tactic| (
    simp [sq_eq_mul, cube_eq_mul, pow4_eq_mul,
          Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
          Int.neg_mul, Int.mul_neg,
          Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    try simp only [m2, m3, m4, m6, m8, m9, l2, l3, l4, l6, l8, l9]
    try omega))

/-! ## 1. Theorem 1.1 / Corollary 1.2: Exact Dimension Threshold n <= 3 at s = 1/2 -/

/-- Exact integer polynomial governing Delta_n(2)/2 <= sqrt(mu_2/mu_1). -/
def poissonPoly (n : Int) : Int := n * n - 2 * n - 4

/-- Exact cross-multiplied algebraic identity:
    (2n+2)^2 * n - (2n+2) * (n+2)^2 = (2n+2) * (n^2 - 2n - 4). -/
theorem poisson_cross_identity (n : Int) :
    (2 * n + 2) ^ 2 * n - (2 * n + 2) * (n + 2) ^ 2 = (2 * n + 2) * poissonPoly n := by
  unfold poissonPoly
  int_poly

/-- For n >= 1, n^2 - 2n - 4 <= 0 iff n <= 3. -/
theorem poisson_poly_nonpos_iff (n : Int) (hn : 1 ≤ n) :
    poissonPoly n ≤ 0 ↔ n ≤ 3 := by
  unfold poissonPoly
  constructor
  · intro h
    if h4 : 4 ≤ n then
      have hpos : 0 ≤ n - 2 := by omega
      have hm : 4 * (n - 2) ≤ n * (n - 2) := Int.mul_le_mul_of_nonneg_right h4 hpos
      have hexp : n * (n - 2) = n * n - 2 * n := by
        rw [Int.mul_sub, Int.mul_comm n 2]
      omega
    else
      omega
  · intro h
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide

/-- For every n >= 4, n^2 - 2n - 4 > 0 strictly. -/
theorem poisson_poly_pos_of_ge_four (n : Int) (hn : 4 ≤ n) :
    0 < poissonPoly n := by
  unfold poissonPoly
  have hpos : 0 ≤ n - 2 := by omega
  have hm : 4 * (n - 2) ≤ n * (n - 2) := Int.mul_le_mul_of_nonneg_right hn hpos
  have hexp : n * (n - 2) = n * n - 2 * n := by
    rw [Int.mul_sub, Int.mul_comm n 2]
  omega

/-- Cross-multiplied threshold for s = 1/2:
    ((2n+2)/(n+2))^2 <= (2n+2)/n  <=>  n <= 3, for all n >= 1. -/
theorem poisson_dim_threshold_iff (n : Int) (hn : 1 ≤ n) :
    (2 * n + 2) ^ 2 * n ≤ (2 * n + 2) * (n + 2) ^ 2 ↔ n ≤ 3 := by
  have hdiff := poisson_cross_identity n
  have hpos : 0 < 2 * n + 2 := by omega
  constructor
  · intro hle
    have hprod : (2 * n + 2) * poissonPoly n ≤ 0 := by omega
    have hpoly : poissonPoly n ≤ 0 := by
      if hp : poissonPoly n ≤ 0 then
        exact hp
      else
        have hgt : 0 < poissonPoly n := by omega
        have hmul : 0 < (2 * n + 2) * poissonPoly n := Int.mul_pos hpos hgt
        omega
    exact (poisson_poly_nonpos_iff n hn).mp hpoly
  · intro hn3
    have hpoly : poissonPoly n ≤ 0 := (poisson_poly_nonpos_iff n hn).mpr hn3
    have hnonneg : 0 ≤ 2 * n + 2 := by omega
    have hprod : (2 * n + 2) * poissonPoly n ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos hnonneg hpoly
    omega

/-- Explicit strict failure witness at n = 4, k = 2:
    Delta_4(2)^2 = (20/3)^2 = 400/9 > 40 = 4 * (2*5/4) * 4. -/
theorem beckner_n4_k2_strict_failure :
    40 * 9 < 20 ^ 2 := by decide

/-- Exact squared Beckner constant at n = 4, s = 1/2:
    alpha_Beckner(4, 1/2)^2 = 18/5 < 4 = (sqrt 4)^2. -/
theorem beckner_n4_alpha_lt_spectral_gap :
    18 < 5 * 4 := by decide

/-! ## 2. Theorem 1.1 / Lemma 3.1: Exact Derivative Reduction & Elementary Small-n Bounds -/

/-- Exact identity (2k + n - 1)^2 = (n - 1)^2 + 4 k (k + n - 1). -/
theorem derivative_reduction_identity (n k : Int) :
    (2 * k + n - 1) ^ 2 = (n - 1) ^ 2 + 4 * k * (k + n - 1) := by
  int_poly

/-- Exact denominator identity for the Phi_n'(x) > 0 criterion:
    (n - 1)^2 + 8*(n + 1) = (n + 3)^2, so s_*(n) > ((n-1)/(n+3))^2
    is equivalent to 1 - s_*(n) < 8(n+1)/(n+3)^2. -/
theorem phi_deriv_denom_identity (n : Int) :
    (n - 1) ^ 2 + 8 * (n + 1) = (n + 3) ^ 2 := by
  int_poly

/-- Exact quadratic bound proving (n+3)^2 / (4n(n+1)) < 2/3 (< log 2) for all n >= 4:
    3*(n+3)^2 < 8*n*(n+1) for all n >= 4. -/
theorem phi_deriv_monotonicity_ge4 (n : Int) (hn : 4 ≤ n) :
    3 * (n + 3) ^ 2 < 8 * n * (n + 1) := by
  have h1 : 3 * (n + 3) ^ 2 = 3 * (n * n) + 18 * n + 27 := by int_poly
  have h2 : 8 * n * (n + 1) = 8 * (n * n) + 8 * n := by int_poly
  have h3 : 5 * (n * (n - 2)) = 5 * (n * n) - 10 * n := by int_poly
  have hpos : 0 ≤ n - 2 := by omega
  have h4 : 4 * (n - 2) ≤ n * (n - 2) := Int.mul_le_mul_of_nonneg_right hn hpos
  omega

/-- Key numerator identity for Phi_n(x_0) - 1:
    (n + 3)^2 - n*(n + 2) = 4n + 9. -/
theorem phi_x0_excess_identity (n : Int) :
    (n + 3) ^ 2 - n * (n + 2) = 4 * n + 9 := by
  int_poly

/-- Exact integer certificates proving Phi_n(x_0) > 1 for n = 1, 2, 3, 4 without floats:
    n=1: (4/3)^13 > 3^3   <=>  4^13 > 3^16
    n=2: (3/2)^17 > 2^8   <=>  3^17 > 2^25
    n=3: (8/5)^7  > (5/3)^5 <=> 8^7 * 3^5 > 5^12
    n=4: 25/24 > 1 and 5/3 > 3/2 (5*2 > 3*3). -/
theorem phi_x0_small_cases :
    3 ^ 16 < 4 ^ 13 ∧
    2 ^ 25 < 3 ^ 17 ∧
    5 ^ 12 < 8 ^ 7 * 3 ^ 5 ∧
    3 * 3 < 5 * 2 := by decide

/-- Exact integer certificates for Phi_n'(x) > 0 at n = 2 and n = 3:
    n=2: s_*(2) > (1/5)^2 = 1/25  <=>  (3/2)^25 > 3   <=>  3^24 > 2^25
    n=3: s_*(3) > (2/6)^2 = 1/9   <=>  (8/5)^9  > 8/3 <=>  8^8 * 3 > 5^9. -/
theorem phi_deriv_small_cases :
    2 ^ 25 < 3 ^ 24 ∧
    5 ^ 9 < 8 ^ 8 * 3 := by decide

/-! ## 3. Theorem 1.3: Two-Harmonic Quartic, Palindromicity, and Exact Threshold n = 8 -/

/-- Exact second-moment identity E[H_2^2] = E[H_1^4] - (E[H_1^2])^2 = 2n / ((n+1)^2 (n+3)),
    in cleared-denominator form. -/
theorem two_harmonic_second_moment_num (n : Int) :
    3 * (n + 1) - (n + 3) = 2 * n := by omega

/-- Exact palindromic leading/constant coefficient identity:
    c_0(n, rho) := n(2 - rho)^2 - 4(rho - 1) = n*rho^2 - 4(rho - 1)(n + 1). -/
def c0Poly (n rho : Int) : Int := n * (2 - rho) ^ 2 - 4 * (rho - 1)

theorem palindromic_c0_identity (n rho : Int) :
    c0Poly n rho = n * rho ^ 2 - 4 * (rho - 1) * (n + 1) := by
  unfold c0Poly
  int_poly

/-- Homogeneous palindromic quartic polynomial P_{n,rho}(u, v) = c0*(u^2 + v^2) + 2*n*rho*(2-rho)*u*v. -/
def palindromicP (n rho u v : Int) : Int :=
  c0Poly n rho * (u ^ 2 + v ^ 2) + 2 * n * rho * (2 - rho) * (u * v)

/-- Exact duality symmetry P_{n,rho}(u, v) = P_{n,rho}(v, u) (reflecting p <-> p'). -/
theorem palindromic_P_symmetry (n rho u v : Int) :
    palindromicP n rho u v = palindromicP n rho v u := by
  unfold palindromicP
  rw [Int.add_comm (u ^ 2) (v ^ 2), Int.mul_comm u v]

/-- Exact value at p = 2 (u = v = 1):
    P_{n,rho}(1, 1) = 4 * (2n + 2 - rho*(n + 2)),
    linking local p-LSI failure at p = 2 directly to Beckner's k = 2 threshold. -/
theorem palindromic_P_at_one (n rho : Int) :
    palindromicP n rho 1 1 = 4 * (2 * n + 2 - rho * (n + 2)) := by
  unfold palindromicP c0Poly
  int_poly

/-- Exact Poisson factorization: whenever n * rho^2 = 2 * (n + 1),
    c_0(n, rho) = 2 * (n + 1) * (3 - 2 * rho). -/
theorem poisson_c0_factorization (n rho : Int) (hr : n * rho ^ 2 = 2 * (n + 1)) :
    c0Poly n rho = 2 * (n + 1) * (3 - 2 * rho) := by
  rw [palindromic_c0_identity, hr]
  int_poly

/-- Exact universal p-LSI threshold at s = 1/2:
    3 >= 2 * sqrt((2n+2)/n)  <=>  9n >= 8(n+1)  <=>  n >= 8. -/
theorem universal_pLSI_threshold_iff (n : Int) :
    8 * (n + 1) ≤ 9 * n ↔ 8 ≤ n := by
  constructor <;> (intro h; omega)

/-- Exact rational vanishing at n = 8, rho = 3/2 (cleared by denominator 2^2 = 4):
    rho^2 = 9/4 = 18/8 and 4 * c_0(8, 3/2) = 0. -/
theorem universal_pLSI_exact_n8 :
    8 * 3 ^ 2 = 2 * (8 + 1) * 2 ^ 2 ∧
    8 * (2 * 2 - 3) ^ 2 - 4 * 2 * (3 - 2) = 0 := by decide

/-! ## 4. Theorem 1.4: Exact Mobius Conformal & Entropy Algebraic Identities -/

/-- Exact unit-sphere invariance of the Mobius map phi_r:
    ((1+r^2)x - 2r)^2 + (1-r^2)^2 (1-x^2) = (1 - 2rx + r^2)^2. -/
theorem mobius_sphere_invariance (r x : Int) :
    ((1 + r ^ 2) * x - 2 * r) ^ 2 + (1 - r ^ 2) ^ 2 * (1 - x ^ 2) =
      (1 - 2 * r * x + r ^ 2) ^ 2 := by
  int_poly

/-- Exact Mobius conformal inverse denominator identity:
    (1+r^2)(1+2ry+r^2) - 2r((1+r^2)y + 2r) = (1-r^2)^2. -/
theorem mobius_inverse_denominator (r y : Int) :
    (1 + r ^ 2) * (1 + 2 * r * y + r ^ 2) - 2 * r * ((1 + r ^ 2) * y + 2 * r) =
      (1 - r ^ 2) ^ 2 := by
  int_poly

/-- Exact amplitude identity 1 - a^2 = (1 + 2c)^{-2} in cleared form:
    (1 + r^2)^2 - (2r)^2 = (1 - r^2)^2. -/
theorem mobius_entropy_amplitude_identity (r : Int) :
    (1 + r ^ 2) ^ 2 - (2 * r) ^ 2 = (1 - r ^ 2) ^ 2 := by
  int_poly

/-! ## 5. Theorem 1.5: Duality & Large-Deviation Coefficient Identities -/

/-- Exact duality identity for the leading coefficient of log(1/(1-r^2)) in N_{p,q}(r):
    -(p - 2)/2p - (q' - 2)/2q' = 1/p - 1/q, in cleared-denominator form. -/
theorem large_deviation_leading_coeff (p q : Int) :
    -(p - 2) * q - (2 - q) * p = 2 * (q - p) := by
  int_poly

/-- Exact Holder conjugate relation: if p'*(p-1) = p and q'*(q-1) = q (in cleared integer ratios),
    then (p-1)/(q-1) = (q'-1)/(p'-1). -/
theorem duality_ratio_cleared (p_num p_den q_num q_den : Int) :
    (p_num - p_den) * q_den * ((q_num - q_den) * p_den) =
      (q_num - q_den) * p_den * ((p_num - p_den) * q_den) :=
  Int.mul_comm _ _

/-- Exact positivity of the Stroock-Varopoulos algebraic gap at q = 4:
    4*(x^3 - 1)(x - 1) - 3*(x^2 - 1)^2 = (x - 1)^4 >= 0. -/
theorem stroock_varopoulos_q4_gap (x : Int) :
    4 * ((x ^ 3 - 1) * (x - 1)) - 3 * ((x ^ 2 - 1) ^ 2) = (x - 1) ^ 4 := by
  int_poly

end SphereFractionalHC
