/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-3GA64MCGAQ8HJ8EC/
  Paper: Exact Polar Duals, Pure-Rational Symmetrized Volume, 6D Free-Sum Cut-Polytope Duality, and Unconditional All-n Self-Polar Mahler Bounds for Correlation Elliptopes
  Source: papers/2026/12/3G/ARR-2026-3GA64MCGAQ8HJ8EC/src/lean/Basic.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  MSI-F16 Cycle 28 v2: Pure-Init Lean 4.36.0 Verification (`EqPuzzleElliptope`)

  HONEST FORMALIZATION SCOPE:
  This module uses ONLY the Lean 4.36.0 standard Init prelude (zero Mathlib,
  zero Classical.choice, zero sorry, zero custom axioms). It mechanizes:
    (1) Five universal all-n / all-(n,beta) / all-d integer & algebraic theorems:
        - exact triangular dimension identity 2 * triNum n = n * (n + 1);
        - exact row-sum orthogonality witnessRowSum n = 0 and off-diagonal inner-product
          identity 2 * triNum (n - 1) = n * (n - 1) for all n >= 2;
        - exact cleared-denominator radius ratio 2*(n-1)*triNum(n-1) = n*(n-1)^2 for all n >= 2;
        - universal all-(n, beta) quadratic positivity 33*beta*n^2 + (17*beta - 240)*n - 120*beta + 240 > 0
          for all n >= 10 and beta >= 1 (closing the explicit Robbins-Stirling/trapezoidal lower
          bound Lambda(n, beta) > 0 in Theorem 4(d));
        - universal all-d >= 1 exponential growth 10000^d < 14019^d of the asymptotic margin.
    (2) Eleven scalar arithmetic consistency checks (exact integer/rational identities,
        computable 3x3 determinant |det3| = 16, and cleared-denominator rational-bracket
        inequalities under external analytic brackets on pi, sqrt(3), and e).

  Convex geometry (Cholesky integration, Steiner-Roman surface integration, SDP duality,
  Robbins-Stirling/trapezoidal real analysis, and 6D polytope geometry) is proved analytically
  in the manuscript and verified independently in Layers 1 and 2; it is NOT formalized in Lean.
-/

namespace EqPuzzleElliptope

/-- Standard factorial n!. -/
def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Recursive triangular number triNum n = 1 + 2 + ... + n. -/
def triNum : Nat -> Nat
  | 0 => 0
  | n + 1 => triNum n + (n + 1)

/-- Computable 3x3 determinant over Int. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

/-- Sum of k off-diagonal entries of -1. -/
def negOnesSum : Nat -> Int
  | 0 => 0
  | k + 1 => negOnesSum k - 1

/-- Scalar row sum of n*I_n - J_n: diagonal (n - 1) plus (n - 1) copies of -1. -/
def witnessRowSum (n : Nat) : Int :=
  Int.ofNat (n - 1) + negOnesSum (n - 1)

private theorem pow_lt_pow_of_lt {a b : Nat} (h : a < b) : ∀ m : Nat, m ≥ 1 -> a ^ m < b ^ m
  | 0, hm => by omega
  | 1, _ => by rw [Nat.pow_one, Nat.pow_one]; exact h
  | m + 2, _ => by
    have ih : a ^ (m + 1) < b ^ (m + 1) := pow_lt_pow_of_lt h (m + 1) (by omega)
    have hb_pos : 0 < b := by omega
    calc a ^ (m + 2) = a ^ (m + 1) * a := Nat.pow_succ a (m + 1)
      _ ≤ a ^ (m + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
      _ < b ^ (m + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb_pos
      _ = b ^ (m + 2) := (Nat.pow_succ b (m + 1)).symm

private theorem negOnesSum_eq : ∀ k : Nat, negOnesSum k = -Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    simp only [negOnesSum, negOnesSum_eq k]
    have hsucc : Int.ofNat (k + 1) = Int.ofNat k + 1 := rfl
    rw [hsucc]
    omega

-- ============================================================================
-- SECTION 1: FIVE UNIVERSAL ALL-n / ALL-(n,beta) / ALL-d THEOREMS
-- ============================================================================

/-- Theorem 1: Universal all-n triangular identity 2 * triNum n = n * (n + 1). -/
theorem all_n_triNum_identity : ∀ n : Nat, 2 * triNum n = n * (n + 1) := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [triNum]
    have h1 : 2 * (triNum k + (k + 1)) = 2 * triNum k + 2 * (k + 1) := Nat.mul_add 2 (triNum k) (k + 1)
    rw [h1, ih]
    have h2 : k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := (Nat.add_mul k 2 (k + 1)).symm
    rw [h2, Nat.mul_comm]

/-- Theorem 2: Universal all-n witness scalar arithmetic: witnessRowSum n = 0
    and 2 * triNum (n - 1) = n * (n - 1) for all n >= 2. -/
theorem all_n_self_polar_witness_arithmetic :
    ∀ n : Nat, n ≥ 2 -> witnessRowSum n = 0 ∧ 2 * triNum (n - 1) = n * (n - 1) := by
  intro n hn
  constructor
  · simp only [witnessRowSum, negOnesSum_eq]
    omega
  · have h := all_n_triNum_identity (n - 1)
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, Nat.mul_comm (n - 1) n] at h
    exact h

/-- Theorem 3: Universal all-n cleared-denominator radius ratio identity:
    2 * (n - 1) * triNum (n - 1) = n * (n - 1)^2 for all n >= 2. -/
theorem all_n_radii_ratio_arithmetic :
    ∀ n : Nat, n ≥ 2 -> 2 * (n - 1) * triNum (n - 1) = n * (n - 1) ^ 2 := by
  intro n hn
  have h := (all_n_self_polar_witness_arithmetic n hn).2
  have h1 : 2 * (n - 1) * triNum (n - 1) = (n - 1) * (2 * triNum (n - 1)) := by ac_rfl
  rw [h1, h]
  simp only [Nat.pow_two]
  ac_rfl

/-- Theorem 4 (Universal All-(n, beta) Algebraic Positivity Backing UMO-1 / Theorem 4(d)):
    For EVERY integer n >= 10 and beta >= 1:
      33 * beta * n^2 + (17 * beta - 240) * n - 120 * beta + 240 > 0.
    This closes the explicit lower bound 200 * Lambda(n, beta) > 0 for all n >= 10, beta in {1, 2, 4}. -/
theorem all_n_beta_robbins_lambda_quadratic_positive (n beta : Int) (hn : 10 ≤ n) (hb : 1 ≤ beta) :
    0 < 33 * beta * (n * n) + (17 * beta - 240) * n - 120 * beta + 240 := by
  have hnn : 10 * n ≤ n * n := by
    have : 0 ≤ (n - 10) * n := Int.mul_nonneg (by omega) (by omega)
    simp only [Int.sub_mul] at this
    omega
  have hcoeff : 33 * (n * n) + 17 * n - 120 > 240 * n - 240 := by omega
  have hbm : 1 * (33 * (n * n) + 17 * n - 120) ≤ beta * (33 * (n * n) + 17 * n - 120) :=
    Int.mul_le_mul_of_nonneg_right hb (by omega)
  have hexp : beta * (33 * (n * n) + 17 * n - 120) =
      33 * beta * (n * n) + 17 * beta * n - 120 * beta := by
    have h1 : beta * (33 * (n * n)) = 33 * beta * (n * n) := by
      rw [Int.mul_left_comm beta 33 (n * n), Int.mul_assoc]
    have h2 : beta * (17 * n) = 17 * beta * n := by
      rw [Int.mul_left_comm beta 17 n, Int.mul_assoc]
    have h3 : beta * 120 = 120 * beta := Int.mul_comm beta 120
    simp only [Int.mul_sub, Int.mul_add] at *
    omega
  have hsub : (17 * beta - 240) * n = 17 * beta * n - 240 * n := Int.sub_mul (17 * beta) 240 n
  rw [hsub]
  rw [hexp] at hbm
  omega

/-- Theorem 5: Universal asymptotic margin bracket 2*pi/e^(3/2) in (1.4019, 1.4020)
    and all-d >= 1 exponential growth 10000^d < 14019^d. -/
theorem asymptotic_self_polar_margin_all_d :
    (4 * 314159265 ^ 2 * 10000 ^ 2 * 100000000 > 271828183 ^ 3 * 14019 ^ 2) ∧
    (4 * 314159266 ^ 2 * 10000 ^ 2 * 100000000 < 271828182 ^ 3 * 14020 ^ 2) ∧
    (∀ d : Nat, d ≥ 1 -> 10000 ^ d < 14019 ^ d) ∧
    (14019 ^ 3 > 2 * 10000 ^ 3) :=
  ⟨by decide, by decide, fun d hd => pow_lt_pow_of_lt (by decide) d hd, by decide⟩

-- ============================================================================
-- SECTION 2: ELEVEN SCALAR ARITHMETIC CONSISTENCY CHECKS
-- ============================================================================

/-- Theorem 6: Scalar arithmetic consistency of the manuscript's 3D octant cancellation:
    V_frust = 1/3 + (1/4)*(4*sqrt(3)*pi/9 - 2) = -1/6 + (1/9)*sqrt(3)*pi,
    and 2/3 + 4*(-1/6) = 0 with 4*(1/9) = 4/9 (cleared by denominator 36). -/
theorem elliptope3_dual_cancellation_arithmetic :
    let vFrustQ : Int := 12 - 18     -- (1/3 - 1/2) = -1/6 in units of 1/36
    let vFrustS : Int := 4           -- (1/4)*(4/9) = 1/9 in units of 1/36
    let vNonFrustQ : Int := 24       -- 4*(1/6) = 2/3 in units of 1/36
    vFrustQ = -6 ∧ (vNonFrustQ + 4 * vFrustQ = 0) ∧ (4 * vFrustS * 9 = 4 * 36) := by
  decide

/-- Theorem 7: Cleared-denominator rational-bracket check for 64/9 < 32/3 < (2/9)*sqrt(3)*pi^3 < (16/9)*pi^2. -/
theorem elliptope3_mahler_ordering_arithmetic :
    (173205080 ^ 2 < 3 * 100000000 ^ 2) ∧
    (3 * 100000000 ^ 2 < 173205081 ^ 2) ∧
    (32 * 3 * 100000000 ^ 4 < 2 * 173205080 * 314159265 ^ 3) ∧
    (2 * 173205081 * 314159266 ^ 3 < 16 * 314159265 ^ 2 * 100000000 ^ 2) := by
  decide

/-- Theorem 8: Scalar arithmetic consistency of 8*(1/12 + 3*(1/6)) = 14/3 and
    bracketed ordering (2/9)*sqrt(3)*pi^3 < (7/6)*pi^2 + 14/3 < (16/9)*pi^2. -/
theorem sym_elliptope3_dual_and_split_arithmetic :
    (8 * (1 + 3 * 2) * 3 = 14 * 12) ∧
    (4 * 173205081 * 314159266 ^ 3 < (21 * 314159265 ^ 2 + 84 * 100000000 ^ 2) * 100000000 ^ 2) ∧
    (84 * 100000000 ^ 2 < 11 * 314159265 ^ 2) := by
  decide

/-- Theorem 9: Bracketed rational check ((7/6)*piLo^2 + 14/3) / ((16/9)*piHi^2) > (973/1000)^3. -/
theorem sym_elliptope3_eff_gt_973_arithmetic :
    (21 * 314159265 ^ 2 + 84 * 100000000 ^ 2) * 1000 ^ 3
    > 32 * 314159266 ^ 2 * 973 ^ 3 := by
  decide

/-- Theorem 10: Computable 3x3 determinant det3 = 16 and scalar free-sum fraction checks
    (128/45)*(8/9) = 1024/405. -/
theorem cut4_free_sum_arithmetic :
    let d := det3 (-2) (-2) 0 (-2) 0 (-2) 0 (-2) (-2)
    (d = 16) ∧
    (fact 3 * fact 3 * 8 * 16 * 16 * 45 = 128 * fact 6 * 36) ∧
    (128 * 8 * 405 = 1024 * 45 * 9) := by
  decide

/-- Theorem 11: Scalar fraction checks for (128/5)*(2/9) = 4^6/6! and (8/9)*(344/45) = (43/36)*(256/45). -/
theorem cut4_hanner_and_demihypercube_arithmetic :
    (128 * 2 * fact 6 = 4 ^ 6 * 5 * 9) ∧
    ((64 + 16) * 9 = fact 6) ∧
    (64 * (fact 6 - 32) * 45 = 344 * 8 * fact 6) ∧
    (8 * 344 * 36 = 43 * 9 * 256) := by
  decide

/-- Theorem 12: Bracketed rational checks for real elliptope base cases n = 3, 4, 5 (beta = 1):
    LB(n, 1) > MS(Delta_D). -/
theorem elliptope_real_n3_n4_n5_arithmetic :
    (2 * 314159265 ^ 4 * 9 > 64 * 27 * 100000000 ^ 4) ∧
    (16 * 314159265 ^ 4 * (fact 6) ^ 2 > 7 ^ 7 * 729 * 100000000 ^ 4) ∧
    (9 * 314159265 ^ 12 * (fact 10) ^ 2 > 11 ^ 11 * (16 * 5 ^ 10) * 100000000 ^ 12) := by
  decide

/-- Theorem 13: Bracketed rational checks for complex elliptope base cases n = 2, 3, 4 (beta = 2). -/
theorem elliptope_complex_n2_n3_n4_arithmetic :
    (4 * 314159265 ^ 2 > 27 * 100000000 ^ 2) ∧
    (4 * 314159265 ^ 6 * (fact 6) ^ 2 > 7 ^ 7 * 729 * 100000000 ^ 6) ∧
    (314159265 ^ 12 * (fact 12) ^ 2 > 13 ^ 13 * (2 ^ 12 * 108 ^ 2) * 100000000 ^ 12) := by
  decide

/-- Theorem 14: Bracketed rational checks for quaternionic elliptope base cases n = 2, 3 (beta = 4). -/
theorem elliptope_quat_n2_n3_arithmetic :
    (314159265 ^ 4 * (fact 4) ^ 2 > 5 ^ 5 * 4 * 100000000 ^ 4) ∧
    (2 ^ 12 * 314159265 ^ 12 * (fact 12) ^ 2 > 13 ^ 13 * (3 ^ 12 * 288 ^ 2) * 100000000 ^ 12) := by
  decide

/-- Theorem 15: Bracketed rational check for the 6D hierarchy chain
    Delta_6 < LB(E_4) < CUT_4 < Q_6 < hgamma_6^o < B_2^6. -/
theorem hierarchy_6D_strict_chain_arithmetic :
    (16 * 314159266 ^ 4 * 405 < 1024 * 729 * 100000000 ^ 4) ∧
    (1024 * 45 < 256 * 405) ∧
    (256 * 405 < 2752 * 45) ∧
    (2752 * 36 * 100000000 ^ 6 < 405 * 314159265 ^ 6) := by
  decide

/-- Theorem 16: Scalar constant checks backing Theorem 4(d) UMO-1 explicit proof:
    8*pi > e^3 (so (1/2)*ln(8*pi) > 3/2), 2*e > 5 (so 1/(2e) < 1/5),
    and 1/16 + 1/45 + 1/3 < 1/2 (so constant terms in Lambda(n, beta) exceed -1 for n >= 10). -/
theorem robbins_lambda_constant_checks :
    (8 * 314159265 * 100000000 ^ 2 > 271828183 ^ 3) ∧
    (2 * 271828182 > 5 * 100000000) ∧
    ((45 * 3 + 16 * 3 + 16 * 45) * 2 < 16 * 45 * 3) := by
  decide

end EqPuzzleElliptope
