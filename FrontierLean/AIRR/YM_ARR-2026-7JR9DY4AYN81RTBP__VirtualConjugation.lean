/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7JR9DY4AYN81RTBP/
  Paper: Multi-Slot Virtual Channel Conjugation: Exact Two-Slot Architecture Collapse, State-Transposition Phase Transitions, and Asymptotic Overhead Convergence to Unity
  Source: papers/2026/12/7J/ARR-2026-7JR9DY4AYN81RTBP/src/lean/VirtualConjugation.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  VirtualConjugation.lean
  Pure-Init Lean 4.36.0 formalization of the exact algebraic, PSD, causality,
  determinant, residue, and phase-transition core for:
    "Multi-Slot Virtual Channel Conjugation: Exact Two-Slot Architecture Collapse,
     State-Transposition Phase Transitions, and Asymptotic Overhead Convergence to Unity"
  Author: Lluis Eriksson
  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide, zero grind.
-/

namespace VirtualConjugation

-- Helper: canonical integer polynomial normalization (pure Init, zero Classical.choice, zero grind)
syntax "poly_eq" : tactic
macro_rules
  | `(tactic| poly_eq) =>
    `(tactic| (
      simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
            Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      try simp [← Int.mul_assoc]
      try omega))

theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hx hx
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

theorem mul_nonneg_int {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

-- ============================================================================
-- SECTION 1: THEOREM 1.2 PRIMAL 2-SLOT PARALLEL COMB (EXACT RANK-1 PSD & CAUSALITY)
-- ============================================================================

theorem primal_blockE_plus_rank1_det (dB : Int) :
    (3 * (dB + 1) * (dB + 1)) * (3 * (dB - 1) * (dB - 1))
      - (3 * (dB * dB - 1)) * (3 * (dB * dB - 1)) = 0 := by
  poly_eq

theorem primal_blockO_plus_rank1_det (dB : Int) :
    (2 * dB * dB + 1) * (2 * dB * dB + 1)
      - (2 * dB * dB + 1) * (2 * dB * dB + 1) = 0 :=
  Int.sub_self _

theorem primal_blockE_minus_rank1_det (dB : Int) :
    (2 * dB * dB + 1) * (2 * dB * dB + 1)
      - (-(2 * dB * dB + 1)) * (-(2 * dB * dB + 1)) = 0 := by
  rw [Int.neg_mul_neg]
  exact Int.sub_self _

theorem primal_blockO_minus_rank1_det (dB : Int) :
    (3 * (dB - 1) * (dB - 1)) * (3 * (dB + 1) * (dB + 1))
      - (-(3 * (dB * dB - 1))) * (-(3 * (dB * dB - 1))) = 0 := by
  poly_eq

-- Parallel-comb causality on M0+ (identical to M1-)
theorem primal_causality_M0_plus (dB : Int) :
    2 * (dB - 1) * (3 * (dB + 1) * (dB + 1))
      - 2 * (dB + 1) * (2 * dB * dB + 1)
      - (dB - 2) * (2 * (dB + 1) * (dB + 2)) = 0 := by
  poly_eq

-- Parallel-comb causality on M1+ (identical to M0-)
theorem primal_causality_M1_plus (dB : Int) :
    (dB + 2) * (2 * (dB - 1) * (dB - 2))
      + 2 * (dB - 1) * (2 * dB * dB + 1)
      - 2 * (dB + 1) * (3 * (dB - 1) * (dB - 1)) = 0 := by
  poly_eq

-- Parallel-comb causality on T0+
theorem primal_causality_T0_plus (dB : Int) :
    (dB + 2) * (6 * (dB + 1)) - 2 * (dB + 1) * (3 * (dB + 1) + 3) = 0 := by
  poly_eq

-- Parallel-comb causality on T0-
theorem primal_causality_T0_minus (dB : Int) :
    2 * (dB - 1) * (3 * (dB + 1)) - 2 * (dB + 1) * 3 - (dB - 2) * (6 * (dB + 1)) = 0 := by
  poly_eq

-- TP normalization: gamma_+ - gamma_- = 1 (cleared denom 3*dB)
theorem primal_tp_normalization (dA dB : Int) :
    (dA * dB * dB - dA + 2 * dB + 1) - (dB - 1) * (dA * dB + dA - 1) = 3 * dB := by
  poly_eq

-- Total overhead: gamma_+ + gamma_- = (2 dA (dB^2 - 1) + dB + 2) / (3 dB)
theorem primal_overhead_formula (dA dB : Int) :
    (dA * dB * dB - dA + 2 * dB + 1) + (dB - 1) * (dA * dB + dA - 1)
      = 2 * dA * (dB * dB - 1) + dB + 2 := by
  poly_eq

-- Strict saving identity: 3*dB*(g_1 - g_2^UB) = (dB - 1) * (dA * (dB - 2) + 2)
theorem primal_saving_identity (dA dB : Int) :
    3 * dB * (dA * (dB - 1) + 1) - (2 * dA * (dB * dB - 1) + dB + 2)
      = (dB - 1) * (dA * (dB - 2) + 2) := by
  poly_eq

-- Strict improvement g_2^UB(dA, dB) < g_1(dA, dB) for EVERY dA >= 1, dB >= 2
theorem primal_strictly_beats_g1 (dA dB : Int) (hA : 1 ≤ dA) (hB : 2 ≤ dB) :
    2 * dA * (dB * dB - 1) + dB + 2 < 3 * dB * (dA * (dB - 1) + 1) := by
  have hdiff := primal_saving_identity dA dB
  have h1 : 0 < dB - 1 := by omega
  have h2 : 0 ≤ dA * (dB - 2) := mul_nonneg_int (by omega) (by omega)
  have h3 : 0 < dA * (dB - 2) + 2 := by omega
  have hpos : 0 < (dB - 1) * (dA * (dB - 2) + 2) := mul_pos_int h1 h3
  omega

-- ============================================================================
-- SECTION 2: THEOREM 1.2 ARCHITECTURE COLLAPSE & UNIVERSAL ICO DUAL WITNESS
-- ============================================================================

theorem ico_collapse_det_formula (dA : Int) :
    (4 * dA - (2 * dA - 2)) * (4 * dA - 2 * (dA - 2)) = 4 * (dA + 1) * (dA + 2) := by
  poly_eq

theorem ico_collapse_det_pos (dA : Int) (hA : 3 ≤ dA) :
    0 < 4 * (dA + 1) * (dA + 2) :=
  mul_pos_int (by omega) (by omega)

theorem dual_blockE_plus_rank1_det (dB : Int) :
    ((dB - 1) * (dB - 1)) * ((dB + 1) * (dB + 1))
      - (-(dB - 1) * (dB + 1)) * (-(dB - 1) * (dB + 1)) = 0 := by
  poly_eq

theorem dual_blockE_minus_rank1_det (c : Int) :
    c * c - c * c = 0 := Int.sub_self _

theorem dual_blockO_plus_rank1_det (c : Int) :
    c * c - (-c) * (-c) = 0 := by
  rw [Int.neg_mul_neg]
  exact Int.sub_self _

theorem dual_blockO_minus_rank1_det (dB : Int) :
    ((dB + 1) * (dB + 1)) * ((dB - 1) * (dB - 1))
      - ((dB - 1) * (dB + 1)) * ((dB - 1) * (dB + 1)) = 0 := by
  poly_eq

theorem dual_A0_cubic_pos (dB : Int) (hB : 2 ≤ dB) :
    0 < 2 * dB * dB * dB + 17 * dB * dB - 8 * dB + 4 := by
  have hdecomp :
      2 * dB * dB * dB + 17 * dB * dB - 8 * dB + 4
      = 2 * (dB * dB * dB) + dB * (17 * dB - 8) + 4 := by poly_eq
  have h1 : 0 < dB * dB * dB := mul_pos_int (mul_pos_int (by omega) (by omega)) (by omega)
  have h2 : 0 ≤ dB * (17 * dB - 8) := mul_nonneg_int (by omega) (by omega)
  omega

theorem dual_A0_quartic_sos (dB : Int) :
    2 * dB * dB * dB * dB - 7 * dB * dB * dB + 27 * dB * dB - 8 * dB + 4
      = 2 * (dB * dB) * ((dB - 2) * (dB - 2)) + dB * dB * dB + dB * (19 * dB - 8) + 4 := by
  poly_eq

theorem dual_A0_quartic_pos (dB : Int) (hB : 2 ≤ dB) :
    0 < 2 * dB * dB * dB * dB - 7 * dB * dB * dB + 27 * dB * dB - 8 * dB + 4 := by
  rw [dual_A0_quartic_sos]
  have hsos : 0 ≤ 2 * (dB * dB) * ((dB - 2) * (dB - 2)) :=
    mul_nonneg_int (mul_nonneg_int (by omega) (sq_nonneg_int dB)) (sq_nonneg_int (dB - 2))
  have hd3 : 0 < dB * dB * dB := mul_pos_int (mul_pos_int (by omega) (by omega)) (by omega)
  have h19 : 0 ≤ dB * (19 * dB - 8) := mul_nonneg_int (by omega) (by omega)
  omega

theorem sandwich_gap_identity (dB : Int) :
    (dB + 2) * (2 * dB * dB + 1) - 9 * dB * dB
      = (dB - 2) * (dB - 1) * (2 * dB + 1) := by
  poly_eq

theorem sandwich_gap_zero_at_dB2 :
    (2 - 2 : Int) * (2 - 1) * (2 * 2 + 1) = 0 := by omega

theorem sandwich_gap_lt_one_third (dB : Int) (hB : 2 ≤ dB) :
    (dB - 2) * (dB - 1) * (2 * dB + 1) < dB * (2 * dB * dB + 1) := by
  have hdiff :
      dB * (2 * dB * dB + 1) - (dB - 2) * (dB - 1) * (2 * dB + 1)
      = 5 * (dB * dB) - 2 := by poly_eq
  have hd2 : 4 ≤ dB * dB := by
    have h := mul_nonneg_int (by omega : 0 ≤ dB - 2) (by omega : 0 ≤ dB + 2)
    have hid : (dB - 2) * (dB + 2) = dB * dB - 4 := by poly_eq
    omega
  omega

-- ============================================================================
-- SECTION 3: THEOREM 1.3 STATE-TRANSPOSITION PHASE TRANSITIONS & RESIDUE LAW
-- ============================================================================

theorem state_d3_pure_dominance (a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a + b + 1) * b * (a + 1) < (a + b) * (b + 1) * (a + 2) := by
  have hid :
      (a + b) * (b + 1) * (a + 2) - (a + b + 1) * b * (a + 1)
      = a * a + a * b + b * b + 2 * a + b := by poly_eq
  have h1 : 0 < a * a := mul_pos_int (by omega) (by omega)
  have h2 : 0 < a * b := mul_pos_int (by omega) (by omega)
  have h3 : 0 < b * b := mul_pos_int (by omega) (by omega)
  omega

theorem state_n3_pure_dominance (d : Int) :
    3 * (d - 2) < 3 * (d - 1) := by omega

theorem state_n4_phase_transition_below (d : Int) (hd : d ≤ 6) :
    5 * (d - 2) ≤ 4 * (d - 1) := by omega

theorem state_n4_phase_transition_above (d : Int) (hd : 7 ≤ d) :
    4 * (d - 1) < 5 * (d - 2) := by omega

theorem residue_upper_bound_identity (d m : Int) :
    (d - 1) * m - m * (m - 1) = m * (d - m) := by
  poly_eq

theorem residue_amgm_bound (d k : Int) :
    4 * k * (d - k) ≤ d * d := by
  have hsq : 0 ≤ (d - 2 * k) * (d - 2 * k) := sq_nonneg_int (d - 2 * k)
  have hid : (d - 2 * k) * (d - 2 * k) = d * d - 4 * k * (d - k) := by poly_eq
  omega

theorem mixed_state_exceeds_pure_d4_n9 : 3 * 105 < 32 * 10 := by omega
theorem mixed_state_exceeds_pure_d5_n6 : 4 * 5 < 3 * 7 := by omega
theorem mixed_state_exceeds_pure_d6_n5 : 5 * 75 < 64 * 6 := by omega
theorem mixed_state_exceeds_pure_d7_n4 : 6 * 4 < 5 * 5 := by omega

theorem bgsq_strict_asymptotic_improvement (d : Int) (hd : 3 ≤ d) :
    d * d < 4 * ((d - 1) * (d - 1)) := by
  have hid : 4 * ((d - 1) * (d - 1)) - d * d = (d - 2) * (3 * d - 2) := by poly_eq
  have hpos : 0 < (d - 2) * (3 * d - 2) := mul_pos_int (by omega) (by omega)
  omega

-- ============================================================================
-- SECTION 4: THEOREM 1.1 PBT DEPOLARIZING CONVERSION & ASYMPTOTIC IDENTITY
-- ============================================================================

theorem pbt_depolarizing_conversion (dA N : Int) :
    dA * dA * N - (N + dA * dA - 1) = (dA * dA - 1) * (N - 1) := by
  poly_eq

theorem pbt_depolarizing_pos (dA N : Int) (hA : 2 ≤ dA) (hN : 2 ≤ N) :
    0 < (N - 1) * (N + dA * dA - 1) := by
  have hd2 : 0 < dA * dA := mul_pos_int (by omega) (by omega)
  exact mul_pos_int (by omega) (by omega)

theorem jm_visibility_ratio_identity (k D : Int) :
    2 * (k + D * (D - 1)) - k = k + 2 * D * (D - 1) := by
  poly_eq

theorem pbt_complement_identity (dA N : Int) :
    (N + dA * dA - 1) - (N - 1) = dA * dA := by omega

theorem two_row_even_dominance (d n : Int) (_hd : 4 ≤ d) (hn : 4 ≤ n)
    (hcrit : 2 * d < (d - 3) * n) :
    (d - 1) * n * (n + 4) < 2 * (d - 2) * n * (n + 1) := by
  have hdiff :
      2 * (d - 2) * n * (n + 1) - (d - 1) * n * (n + 4)
      = n * ((d - 3) * n - 2 * d) := by poly_eq
  have hpos : 0 < n * ((d - 3) * n - 2 * d) := mul_pos_int (by omega) (by omega)
  omega

theorem two_row_odd_dominance (d n : Int) (_hd : 4 ≤ d) (_hn : 5 ≤ n)
    (hcrit : 0 < (d - 3) * n * n - (d + 3) * n - 6 * (d - 2)) :
    (d - 1) * n * (n + 5) < 2 * (d - 2) * (n + 3) * (n - 1) := by
  have hdiff :
      2 * (d - 2) * (n + 3) * (n - 1) - (d - 1) * n * (n + 5)
      = (d - 3) * n * n - (d + 3) * n - 6 * (d - 2) := by poly_eq
  omega

end VirtualConjugation
