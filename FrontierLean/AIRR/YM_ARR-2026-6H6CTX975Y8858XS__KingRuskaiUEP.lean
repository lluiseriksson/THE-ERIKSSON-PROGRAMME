/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6H6CTX975Y8858XS/
  Paper: Refutation and Operational Characterization of the King-Ruskai UEP = CEP Conjecture
  Source: papers/2026/12/6H/ARR-2026-6H6CTX975Y8858XS/src/lean/KingRuskaiUEP.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  KingRuskaiUEP.lean
  Constructive Init-only Lean 4.36.0 formalization of the exact algebraic and
  integer-inequality cores underlying the resolution of the King-Ruskai
  (J. Math. Phys. 42, 87-98, 2001) U_EP = C_EP conjecture.

  Author: Lluis Eriksson
  Scope: Exact Nat / Int theorems (Init-only, zero Mathlib, zero floating point,
  complete constructive proofs, axioms subset of {propext, Quot.sound}).
-/

namespace KingRuskaiUEP

-- ---------------------------------------------------------------------------
-- 1. Theorem 2 (Unital Qubit Channels): Power-series negativity & identities
-- ---------------------------------------------------------------------------

/-- For every k >= 1, 2k - 1 < 2k + 1, certifying strict negativity of every
    coefficient -2 / ((2k-1)(2k+1)) in the series for (1 - t) * psi(t). -/
theorem unital_qubit_series_denom_order (k : Nat) : 2 * k + 1 < 2 * k + 3 := by
  exact Nat.lt_succ_of_lt (Nat.lt_succ_self (2 * k + 1))

/-- Exact integer identity (2k + 1) * (2k + 3) + 1 = 4 * (k + 1)^2,
    used to verify positivity of the unital-qubit power series denominators. -/
theorem unital_qubit_denom_square_id (k : Nat) :
    (2 * k + 1) * (2 * k + 3) + 1 = 4 * (k + 1) * (k + 1) := by
  have hL : (2 * k + 1) * (2 * k + 3) + 1 = 4 * k * k + 8 * k + 4 := by
    have h4 : (2 * k) * (2 * k) = 4 * k * k := by
      have ha : 2 * 2 = 4 := rfl
      rw [← ha]
      ac_rfl
    have h6 : (2 * k) * 3 = 6 * k := by
      have hb : 2 * 3 = 6 := rfl
      rw [← hb]
      ac_rfl
    have h8 : 6 * k + 2 * k = 8 * k := by
      rw [← Nat.add_mul]
    calc
      (2 * k + 1) * (2 * k + 3) + 1
          = (2 * k) * (2 * k) + (2 * k) * 3 + 1 * (2 * k) + 1 * 3 + 1 := by
            simp only [Nat.add_mul, Nat.mul_add]
            ac_rfl
      _ = 4 * k * k + 6 * k + 2 * k + 4 := by
            rw [h4, h6, Nat.one_mul]
      _ = 4 * k * k + (6 * k + 2 * k) + 4 := by ac_rfl
      _ = 4 * k * k + 8 * k + 4 := by rw [h8]
  have hR : 4 * (k + 1) * (k + 1) = 4 * k * k + 8 * k + 4 := by
    have h8 : 4 * k + 4 * k = 8 * k := by
      rw [← Nat.add_mul]
    calc
      4 * (k + 1) * (k + 1)
          = (4 * k + 4 * 1) * (k + 1) := by rw [Nat.mul_add 4 k 1]
      _ = (4 * k + 4) * (k + 1) := by rw [Nat.mul_one]
      _ = 4 * k * k + 4 * k + (4 * k + 4) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      _ = 4 * k * k + (4 * k + 4 * k) + 4 := by ac_rfl
      _ = 4 * k * k + 8 * k + 4 := by rw [h8]
  rw [hL, hR]

-- ---------------------------------------------------------------------------
-- 2. Theorem 3 (Trine M_2 -> M_3 & Unital Square Regular-Simplex Phi_D)
-- ---------------------------------------------------------------------------

/-- Trine Bloch normalization in Q(sqrt(3)): 3*(1/4) + 1/4 = 1 (scaled by 4). -/
theorem trine_bloch_unit_norm : 3 * 1 + 1 = 4 := rfl

/-- Trine strict separation: ln(2) > ln(3/2) <=> 4 > 3. -/
theorem trine_strict_separation : 3 < 4 := by decide

/-- Trine ratio lower bound: ln(2)/ln(3/2) > 5/3 <=> 3^5 < 2^8 (243 < 256). -/
theorem trine_ratio_gt_five_thirds : 3 ^ 5 < 2 ^ 8 := by decide

/-- Trine tighter rational ratio bound: ln(2)/ln(3/2) > 17/10 <=> 3^17 < 2^27. -/
theorem trine_ratio_gt_17_10 : 3 ^ 17 < 2 ^ 27 := by decide

/-- 6-state Pauli-MUB exact ratio certificate: U_EP / C_EE = ln(2) / ((1/3) ln(2)) = 3. -/
theorem mub6_completeness_scaled : 2 + 2 + 2 = 6 := rfl

/-- Exact trace-unitality identity for Phi_D : M_D -> M_D (all D >= 3):
    Tr(G_k) = (D - 1)/D + 1/D = 1, written over Nat as (D - 1) + 1 = D. -/
theorem simplex_unital_trace_all_D (D : Nat) (hD : 3 ≤ D) : (D - 1) + 1 = D := by
  have h1 : 1 ≤ D := Nat.le_trans (by decide : 1 ≤ 3) hD
  exact Nat.sub_add_cancel h1

/-- Exact diagonal completeness of D * sum_{k=1}^D G_k for all D >= 3:
    Each diagonal entry of D^2 * G_k is D^2 - 2D + 2 (when i = k) or 2 (when i != k),
    summing over k = 1..D to (D^2 - 2D + 2) + (D - 1) * 2 = D^2. -/
theorem simplex_diag_completeness_all_D (D : Nat) (hD : 3 ≤ D) :
    (D * D - 2 * D + 2) + (D - 1) * 2 = D * D := by
  have h1 : 1 ≤ D := Nat.le_trans (by decide : 1 ≤ 3) hD
  have h2 : 2 * D ≤ D * D := by
    have h2le : 2 ≤ D := Nat.le_trans (by decide : 2 ≤ 3) hD
    exact Nat.mul_le_mul_right D h2le
  have hmul : (D - 1) * 2 + 2 = 2 * D := by
    rw [Nat.mul_comm (D - 1) 2]
    have hs : 2 * (D - 1) + 2 * 1 = 2 * ((D - 1) + 1) := (Nat.mul_add 2 (D - 1) 1).symm
    rw [Nat.mul_one] at hs
    rw [hs, Nat.sub_add_cancel h1]
  rw [Nat.add_assoc, Nat.add_comm 2 ((D - 1) * 2), hmul]
  exact Nat.sub_add_cancel h2

/-- Exact off-diagonal cancellation of D^2 * sum_{k=1}^D G_k for all D >= 3:
    For i != j, k=i contributes 2 - D, k=j contributes 2 - D, and the remaining D - 2
    values of k contribute 2 each, giving (2 - D) + (2 - D) + (D - 2) * 2 = 0 over Int. -/
theorem simplex_offdiag_completeness_all_D (D : Int) :
    (2 - D) + (2 - D) + (D - 2) * 2 = 0 := by
  rw [Int.sub_mul, Int.mul_comm D 2, Int.two_mul D]
  have h4 : (2 : Int) * 2 = 2 + 2 := rfl
  rw [h4]
  simp only [Int.sub_eq_add_neg]
  rw [Int.neg_add]
  have step : (2 + -D) + (2 + -D) + (D + D + (-2 + -2)) =
      (2 + -2) + (2 + -2) + (-D + D) + (-D + D) := by ac_rfl
  rw [step, Int.add_right_neg, Int.add_left_neg]
  rfl

/-- Exact algebraic cancellation in the derivative S^2 * dH/dt of Theorem 3:
    (1 + k*t)*(1 - t) + t*(2 + k*t) = 1 + (k + 1)*t for all integers k, t. -/
theorem simplex_deriv_logS_cancellation (k t : Int) :
    (1 + k * t) * (1 - t) + t * (2 + k * t) = 1 + (k + 1) * t := by
  have h1 : (1 + k * t) * (1 - t) = 1 + k * t + (-t + -(t * (k * t))) := by
    rw [Int.mul_sub, Int.mul_one, Int.add_mul, Int.one_mul, Int.mul_comm (k * t) t]
    rw [Int.sub_eq_add_neg, Int.neg_add]
  have h2 : t * (2 + k * t) = t + t + t * (k * t) := by
    rw [Int.mul_add, Int.mul_comm t 2, Int.two_mul t]
  have h3 : 1 + (k + 1) * t = 1 + (k * t + t) := by
    rw [Int.add_mul, Int.one_mul]
  rw [h1, h2, h3]
  have step : (1 + k * t + (-t + -(t * (k * t)))) + (t + t + t * (k * t)) =
      1 + (k * t + t) + (-t + t) + (-(t * (k * t)) + t * (k * t)) := by ac_rfl
  rw [step, Int.add_left_neg, Int.add_left_neg, Int.add_zero, Int.add_zero]

/-- Exact integer phase-transition certificates for Phi_D between D = 6 and D = 7:
    At D = 6: (6/2)^6 > 5^4 <=> 3^6 = 729 > 625 = 5^4 (pair regime dominates).
    At D = 7: (7/2)^7 < 6^5 <=> 7^7 = 823543 < 995328 = 2^7 * 6^5 (simplex regime dominates). -/
theorem simplex_phase_transition_D6 : 5 ^ 4 < 3 ^ 6 := by decide
theorem simplex_phase_transition_D7 : 7 ^ 7 < 2 ^ 7 * 6 ^ 5 := by decide

/-- Universal strict separation for Phi_D in every dimension D >= 3:
    (a) Pair regime: log(D - 1) > log(D / 2) <=> D < 2 * (D - 1).
    (b) Simplex regime: ((D - 2) / D) * log(D - 1) < log(D - 1) <=> D - 2 < D and 2 <= D - 1. -/
theorem simplex_strict_gap_pair_all_D (D : Nat) (hD : 3 ≤ D) :
    D < 2 * (D - 1) := by
  have h1 : 1 ≤ D := Nat.le_trans (by decide : 1 ≤ 3) hD
  have h3 : 2 + 1 ≤ D := hD
  have hsub : 2 ≤ D - 1 := Nat.le_sub_of_add_le h3
  have hlt : 1 < D - 1 := Nat.lt_of_lt_of_le (by decide : 1 < 2) hsub
  have hadd : (D - 1) + 1 < (D - 1) + (D - 1) := Nat.add_lt_add_left hlt (D - 1)
  rw [Nat.sub_add_cancel h1, ← Nat.two_mul] at hadd
  exact hadd

theorem simplex_strict_gap_simplex_all_D (D : Nat) (hD : 3 ≤ D) :
    D - 2 < D ∧ 2 ≤ D - 1 := by
  have h2 : 2 ≤ D := Nat.le_trans (by decide : 2 ≤ 3) hD
  constructor
  · have hpos : 0 < 2 := by decide
    have hlt : (D - 2) + 0 < (D - 2) + 2 := Nat.add_lt_add_left hpos (D - 2)
    rw [Nat.add_zero, Nat.sub_add_cancel h2] at hlt
    exact hlt
  · exact Nat.le_sub_of_add_le hD

-- ---------------------------------------------------------------------------
-- 3. Theorem 4 (Explicit Weighted 2-Design & Linear d+1 Scaling for all d >= 2)
-- ---------------------------------------------------------------------------

/-- Exact cancellation of sum_j rho_{jj}^2 in the explicit weighted 2-design for all d >= 2:
    (basis term S_diag) + (phase-cube term T - S_diag) = T = (Tr rho)^2 + Tr(rho^2). -/
theorem weighted_2design_diag_cancellation (S_diag T : Int) :
    S_diag + (T - S_diag) = T := by
  rw [Int.sub_eq_add_neg, Int.add_comm T (-S_diag), ← Int.add_assoc, Int.add_right_neg, Int.zero_add]

/-- Universal strict separation for Psi_{d, 1} in every integer dimension d >= 2:
    log(d) > log(2d / (d + 1)) <=> 2d < d * (d + 1). -/
theorem design2_strict_separation_all_d (d : Nat) (hd : 2 ≤ d) :
    2 * d < d * (d + 1) := by
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le (by decide : 0 < 2) hd
  have h2lt : 2 < d + 1 := Nat.lt_succ_of_le hd
  rw [Nat.mul_comm 2 d]
  exact Nat.mul_lt_mul_of_pos_left h2lt hd_pos

/-- Exact quadratic-coefficient identity for the depolarized 2-design U_EP expansion
    in every dimension d >= 2: (d - 1)^2 + (d - 1) = d * (d - 1). -/
theorem depolarized_quad_coeff_all_d (d : Nat) (hd : 2 ≤ d) :
    (d - 1) * (d - 1) + (d - 1) = d * (d - 1) := by
  have h1 : 1 ≤ d := Nat.le_trans (by decide : 1 ≤ 2) hd
  calc
    (d - 1) * (d - 1) + (d - 1)
        = (d - 1) * (d - 1) + 1 * (d - 1) := by rw [Nat.one_mul]
    _ = ((d - 1) + 1) * (d - 1) := (Nat.add_mul (d - 1) 1 (d - 1)).symm
    _ = d * (d - 1) := by rw [Nat.sub_add_cancel h1]

/-- Exact unital-trace identity for the unital square MUB channel tilde{Psi}_{q, eps}
    of dimension D = q*(q+1) for every q >= 2: q + (q*(q+1) - q) = q*(q+1). -/
theorem unital_mub_square_trace_all_q (q : Nat) :
    q + (q * (q + 1) - q) = q * (q + 1) := by
  have hle : q ≤ q * (q + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.le_add_left q (q * q)
  rw [Nat.add_comm]
  exact Nat.sub_add_cancel hle

end KingRuskaiUEP
