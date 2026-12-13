/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1KRDC7XH8Z83A9NC/
  Paper: Hilbert's inequality with unshifted power weights: a zeta cosecant threshold, a full range window, and failure for large exponents
  Source: papers/2026/12/1K/ARR-2026-1KRDC7XH8Z83A9NC/src/lean/YM278.lean (2026-12-13)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-278 Lean layer (Lean 4.36.0, Init only, no Mathlib).

  Hilbert's inequality with unshifted power weights.  This file checks
  (1) the exact algebra used in the split Schur test and the window choice,
  (2) the elementary inequalities used in the logarithmic convexity arguments, and
  (3) every decisive rational inequality exported by verify/verify_zero_float.py
      (outward rounded enclosures produced by Arb), by kernel evaluation (`decide`).
  No placeholder proofs and no compiled evaluation shortcuts are used.
-/

namespace YM278

/-- Hoelder bookkeeping: if alpha/p + beta/q = 1 and 1/p + 1/q = 1 (written with r = 1/p,
    s = 1/q after clearing denominators), then (alpha-1)/p + (beta-1)/q = 0. -/
theorem split_exponents (a b r s : Int) (h1 : a * r + b * s = 1) (h2 : r + s = 1) :
    (a - 1) * r + (b - 1) * s = 0 := by
  rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul]
  omega

/-- The window choice alpha = p - (p-1) beta, with p = P/N and beta = B/N, satisfies
    alpha >= 1 because alpha N^2 - N^2 = (P-N)(N-B). -/
theorem window_alpha_ge_one (P N B : Int) :
    (P * N - (P - N) * B) - N * N = (P - N) * (N - B) := by
  simp only [Int.sub_mul, Int.mul_sub]
  omega

/-- and alpha <= 5 - 4 beta because (5N^2 - 4BN) - alpha N^2 = (5N - P)(N - B). -/
theorem window_alpha_le (P N B : Int) :
    (5 * N * N - 4 * B * N) - (P * N - (P - N) * B) = (5 * N - P) * (N - B) := by
  have h : 4 * B * N = 4 * (N * B) := by rw [Int.mul_assoc, Int.mul_comm B N]
  rw [h]
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
  omega

theorem window_alpha_bounds (P N B : Int) (hP1 : N ≤ P) (hP5 : P ≤ 5 * N)
    (hB1 : B ≤ N) :
    N * N ≤ P * N - (P - N) * B ∧ P * N - (P - N) * B ≤ 5 * N * N - 4 * B * N := by
  have e1 := window_alpha_ge_one P N B
  have e2 := window_alpha_le P N B
  have n1 : 0 ≤ (P - N) * (N - B) := Int.mul_nonneg (by omega) (by omega)
  have n2 : 0 ≤ (5 * N - P) * (N - B) := Int.mul_nonneg (by omega) (by omega)
  constructor <;> omega

/-- Logarithmic convexity core: (a+y)^2 >= a^2 for naturals, used for
    1/(1+t-y)^2 >= 1/(1+t+y)^2. -/
theorem sq_mono (a y : Nat) : a * a ≤ (a + y) * (a + y) :=
  Nat.mul_le_mul (Nat.le_add_right a y) (Nat.le_add_right a y)

/-- kappa = (10/30)/(1 - 10/150) = 5/14 and 5/14 < 1/2 (Proposition 4.1, region (0,1/5]). -/
theorem kappa_value : 10 * 150 * 14 = 5 * 30 * (150 - 10) := by decide
theorem kappa_lt_half : 5 * 2 < 1 * 14 := by decide

/-- Window self duality: the conjugate exponent of 5 is 5/4. -/
theorem window_dual : (5 : Nat) * 4 = 5 * (5 - 1) := by decide

/-- Failure point inside the strip: beta = (19/100) 58 - 1 = 501/50 lies in [0, 56]. -/
theorem strip_member : 19 * 58 - 100 = 1002 ∧ 0 < 1002 ∧ 1002 ≤ 56 * 100 := by decide


/-! ## Rational certificates exported by the Arb layer (U < L, cross multiplied). -/

/-- pi_sq_lt_10 -/
theorem cert_000 : 9869604401089359 * 1 < 10 * 1000000000000000 := by decide

/-- zeta_3_2_lt_pi -/
theorem cert_001 : 2612375348685489 * 1000000000000000 < 3141592653589793 * 1000000000000000 := by decide

/-- C1d_cell_1/5 -/
theorem cert_002 : 668099582572247 * 1000000000000000 < 5440509841591959 * 125000000000000 := by decide

/-- C1d_cell_33/160 -/
theorem cert_003 : 520513913494279 * 1000000000000000 < 5298349504787161 * 100000000000000 := by decide

/-- C1d_cell_17/80 -/
theorem cert_004 : 2537250329366037 * 50000000000000 < 258216874421803 * 500000000000000 := by decide

/-- C1d_cell_7/32 -/
theorem cert_005 : 990424309970911 * 500000000000000 < 2518897366326233 * 200000000000000 := by decide

/-- C1d_cell_9/40 -/
theorem cert_006 : 4837327114412371 * 31250000000000 < 153691112168487 * 1000000000000000 := by decide

/-- C1d_cell_37/160 -/
theorem cert_007 : 4729516181330731 * 500000000000000 < 2402379081498811 * 1000000000000000 := by decide

/-- C1d_cell_19/80 -/
theorem cert_008 : 2314075724182697 * 1000000000000000 < 4697236136820993 * 500000000000000 := by decide

/-- C1d_cell_39/160 -/
theorem cert_009 : 17706059821971 * 1000000000000000 < 4595111825842943 * 3906250000000 := by decide

/-- C1d_cell_1/4 -/
theorem cert_010 : 4442882938158367 * 4000000000000 < 17991960983957 * 1000000000000000 := by decide

/-- C1d_cell_41/160 -/
theorem cert_011 : 174326252540543 * 250000000000000 < 1101378507671207 * 40000000000000 := by decide

/-- C1d_cell_21/80 -/
theorem cert_012 : 427821919282313 * 500000000000000 < 2158679528363141 * 100000000000000 := by decide

/-- C1d_cell_43/160 -/
theorem cert_013 : 2101376359762789 * 500000000000000 < 2116615333313201 * 500000000000000 := by decide

/-- C1d_cell_11/40 -/
theorem cert_014 : 4131467657688331 * 1000000000000000 < 4152860394646041 * 1000000000000000 := by decide

/-- C1d_cell_9/32 -/
theorem cert_015 : 1016025281392797 * 25000000000000 < 101900077996633 * 250000000000000 := by decide

/-- C1d_cell_23/80 -/
theorem cert_016 : 2000206878302273 * 1000000000000000 < 4002434582692551 * 500000000000000 := by decide

/-- C1d_cell_47/160 -/
theorem cert_017 : 3940187224204743 * 1000000000000000 < 3966818673451783 * 1000000000000000 := by decide

/-- C1d_cell_19/64 -/
theorem cert_018 : 3911308759516403 * 125000000000000 < 491493651476193 * 1000000000000000 := by decide

/-- two_sqrt_two_lt_pi -/
theorem cert_019 : 2828427124746191 * 1000000000000000 < 3141592653589793 * 1000000000000000 := by decide

/-- C3a_small_u -/
theorem cert_020 : 370476623636691 * 250000000000000 < 101366277027041 * 1000000000000000 := by decide

/-- C3a_dual -/
theorem cert_021 : 11783113966991 * 500000000000000 < 25016456920086157 * 976562500000 := by decide

/-- C4_failure_p58 -/
theorem cert_022 : 430315582848903 * 50000000000000 < 87528139279003 * 250000000000000 := by decide

/-- the bracket of v0 has width 10^(-12): (v_hi - v_lo) 10^12 = 1 after clearing denominators -/
theorem v0_bracket_width : (160917781097 * 1000000000000 - 321835562193 * 500000000000) * 1000000000000 = 1000000000000 * 500000000000 := by decide

theorem cert_all : (9869604401089359 * 1 < 10 * 1000000000000000) ∧ (2612375348685489 * 1000000000000000 < 3141592653589793 * 1000000000000000) ∧ (668099582572247 * 1000000000000000 < 5440509841591959 * 125000000000000) ∧ (520513913494279 * 1000000000000000 < 5298349504787161 * 100000000000000) ∧ (2537250329366037 * 50000000000000 < 258216874421803 * 500000000000000) ∧ (990424309970911 * 500000000000000 < 2518897366326233 * 200000000000000) ∧ (4837327114412371 * 31250000000000 < 153691112168487 * 1000000000000000) ∧ (4729516181330731 * 500000000000000 < 2402379081498811 * 1000000000000000) ∧ (2314075724182697 * 1000000000000000 < 4697236136820993 * 500000000000000) ∧ (17706059821971 * 1000000000000000 < 4595111825842943 * 3906250000000) ∧ (4442882938158367 * 4000000000000 < 17991960983957 * 1000000000000000) ∧ (174326252540543 * 250000000000000 < 1101378507671207 * 40000000000000) ∧ (427821919282313 * 500000000000000 < 2158679528363141 * 100000000000000) ∧ (2101376359762789 * 500000000000000 < 2116615333313201 * 500000000000000) ∧ (4131467657688331 * 1000000000000000 < 4152860394646041 * 1000000000000000) ∧ (1016025281392797 * 25000000000000 < 101900077996633 * 250000000000000) ∧ (2000206878302273 * 1000000000000000 < 4002434582692551 * 500000000000000) ∧ (3940187224204743 * 1000000000000000 < 3966818673451783 * 1000000000000000) ∧ (3911308759516403 * 125000000000000 < 491493651476193 * 1000000000000000) ∧ (2828427124746191 * 1000000000000000 < 3141592653589793 * 1000000000000000) ∧ (370476623636691 * 250000000000000 < 101366277027041 * 1000000000000000) ∧ (11783113966991 * 500000000000000 < 25016456920086157 * 976562500000) ∧ (430315582848903 * 50000000000000 < 87528139279003 * 250000000000000) :=
  ⟨cert_000, cert_001, cert_002, cert_003, cert_004, cert_005, cert_006, cert_007, cert_008, cert_009, cert_010, cert_011, cert_012, cert_013, cert_014, cert_015, cert_016, cert_017, cert_018, cert_019, cert_020, cert_021, cert_022⟩


end YM278

#print axioms YM278.split_exponents
#print axioms YM278.window_alpha_bounds
#print axioms YM278.sq_mono
#print axioms YM278.kappa_value
#print axioms YM278.cert_all
