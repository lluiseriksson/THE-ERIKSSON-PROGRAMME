/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2XADX0BSYJ82MVAK/
  Paper: Resolution of the Roga-Fannes-Zyczkowski Renyi-2 Additivity Conjectures and Refutation of Map-Entropy-Ratio Additivity
  Source: papers/2026/12/2X/ARR-2026-2XADX0BSYJ82MVAK/src/lean/NearUnitaryRFZ.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  Pure-Init Lean 4.36.0 formalization of the exact algebraic, spectral-threshold,
  and lifted counterexample theorems for the resolution of the
  Roga-Fannes-Zyczkowski (IJQI 2011) additivity conjectures.

  Author: Lluis Eriksson
  Dependencies: Lean 4.36.0 Init only (zero Mathlib, zero Classical.choice,
  zero sorry/admit/native_decide).
-/

namespace NearUnitaryRFZ

-- ============================================================================
-- Helper lemmas over Int (pure Init, zero Classical.choice)
-- ============================================================================

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using hmul

private theorem amgm_sq (a b : Int) : 4 * a * b ≤ (a + b) * (a + b) := by
  have h : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  have hba : b * a = a * b := Int.mul_comm b a
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    simp only [Int.mul_add, Int.add_mul]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  have h3 : 4 * a * b = 4 * (a * b) := Int.mul_assoc 4 a b
  omega

/-- Linear-factor helper: (x + a) * (x + b) = x^2 + (a + b) * x + a * b. -/
private theorem mul_lin (x a b : Int) :
    (x + a) * (x + b) = x * x + (a + b) * x + a * b := by
  have hc : x * b = b * x := Int.mul_comm x b
  simp only [Int.mul_add, Int.add_mul]
  omega

/-- Polynomial multiplication helper: (c2*x^2 + c1*x + c0) * (d2*x^2 + d1*x + d0). -/
private theorem mul_quad (x c2 c1 c0 d2 d1 d0 : Int) :
    (c2 * (x * x) + c1 * x + c0) * (d2 * (x * x) + d1 * x + d0) =
      (c2 * d2) * ((x * x) * (x * x)) + (c2 * d1 + c1 * d2) * (x * (x * x)) +
      (c2 * d0 + c1 * d1 + c0 * d2) * (x * x) + (c1 * d0 + c0 * d1) * x + (c0 * d0) := by
  have t1 : (c2 * (x * x)) * (d2 * (x * x)) = (c2 * d2) * ((x * x) * (x * x)) := by ac_rfl
  have t2 : (c2 * (x * x)) * (d1 * x) = (c2 * d1) * (x * (x * x)) := by ac_rfl
  have t3 : (c2 * (x * x)) * d0 = (c2 * d0) * (x * x) := by ac_rfl
  have t4 : (c1 * x) * (d2 * (x * x)) = (c1 * d2) * (x * (x * x)) := by ac_rfl
  have t5 : (c1 * x) * (d1 * x) = (c1 * d1) * (x * x) := by ac_rfl
  have t6 : (c1 * x) * d0 = (c1 * d0) * x := by ac_rfl
  have t7 : c0 * (d2 * (x * x)) = (c0 * d2) * (x * x) := by ac_rfl
  have t8 : c0 * (d1 * x) = (c0 * d1) * x := by ac_rfl
  simp only [Int.add_mul, Int.mul_add]
  omega

/-- Polynomial multiplication helper: deg-4 times deg-3 over Int. -/
private theorem mul_deg4_deg3 (x a4 a3 a2 a1 a0 b3 b2 b1 b0 : Int) :
    (a4 * ((x * x) * (x * x)) + a3 * (x * (x * x)) + a2 * (x * x) + a1 * x + a0) *
      (b3 * (x * (x * x)) + b2 * (x * x) + b1 * x + b0) =
      (a4 * b3) * ((x * (x * x)) * ((x * x) * (x * x))) +
      (a4 * b2 + a3 * b3) * ((x * x) * ((x * x) * (x * x))) +
      (a4 * b1 + a3 * b2 + a2 * b3) * (x * ((x * x) * (x * x))) +
      (a4 * b0 + a3 * b1 + a2 * b2 + a1 * b3) * ((x * x) * (x * x)) +
      (a3 * b0 + a2 * b1 + a1 * b2 + a0 * b3) * (x * (x * x)) +
      (a2 * b0 + a1 * b1 + a0 * b2) * (x * x) +
      (a1 * b0 + a0 * b1) * x +
      (a0 * b0) := by
  have p43 : (a4 * ((x * x) * (x * x))) * (b3 * (x * (x * x))) = (a4 * b3) * ((x * (x * x)) * ((x * x) * (x * x))) := by ac_rfl
  have p42 : (a4 * ((x * x) * (x * x))) * (b2 * (x * x)) = (a4 * b2) * ((x * x) * ((x * x) * (x * x))) := by ac_rfl
  have p41 : (a4 * ((x * x) * (x * x))) * (b1 * x) = (a4 * b1) * (x * ((x * x) * (x * x))) := by ac_rfl
  have p40 : (a4 * ((x * x) * (x * x))) * b0 = (a4 * b0) * ((x * x) * (x * x)) := by ac_rfl
  have p33 : (a3 * (x * (x * x))) * (b3 * (x * (x * x))) = (a3 * b3) * ((x * x) * ((x * x) * (x * x))) := by ac_rfl
  have p32 : (a3 * (x * (x * x))) * (b2 * (x * x)) = (a3 * b2) * (x * ((x * x) * (x * x))) := by ac_rfl
  have p31 : (a3 * (x * (x * x))) * (b1 * x) = (a3 * b1) * ((x * x) * (x * x)) := by ac_rfl
  have p30 : (a3 * (x * (x * x))) * b0 = (a3 * b0) * (x * (x * x)) := by ac_rfl
  have p23 : (a2 * (x * x)) * (b3 * (x * (x * x))) = (a2 * b3) * (x * ((x * x) * (x * x))) := by ac_rfl
  have p22 : (a2 * (x * x)) * (b2 * (x * x)) = (a2 * b2) * ((x * x) * (x * x)) := by ac_rfl
  have p21 : (a2 * (x * x)) * (b1 * x) = (a2 * b1) * (x * (x * x)) := by ac_rfl
  have p20 : (a2 * (x * x)) * b0 = (a2 * b0) * (x * x) := by ac_rfl
  have p13 : (a1 * x) * (b3 * (x * (x * x))) = (a1 * b3) * ((x * x) * (x * x)) := by ac_rfl
  have p12 : (a1 * x) * (b2 * (x * x)) = (a1 * b2) * (x * (x * x)) := by ac_rfl
  have p11 : (a1 * x) * (b1 * x) = (a1 * b1) * (x * x) := by ac_rfl
  have p10 : (a1 * x) * b0 = (a1 * b0) * x := by ac_rfl
  have p03 : a0 * (b3 * (x * (x * x))) = (a0 * b3) * (x * (x * x)) := by ac_rfl
  have p02 : a0 * (b2 * (x * x)) = (a0 * b2) * (x * x) := by ac_rfl
  have p01 : a0 * (b1 * x) = (a0 * b1) * x := by ac_rfl
  simp only [Int.add_mul, Int.mul_add]
  omega

-- ============================================================================
-- Section 1: Theorem 1 — Rigidity Exclusion in n in {2, 3} & Canonical Gaps
-- ============================================================================

/-- Theorem 1 (Qubit & Qutrit Rigidity Exclusion):
    If 2 * rank(sigma_E) <= n with n <= 3 and rank(sigma_E) >= 1,
    then rank(sigma_E) = 1 (hence nu_2(Phi_1) = 1 and Phi_1 is globally additive). -/
theorem thm1_qubit_qutrit_rigidity (n r : Nat) (hn : n ≤ 3) (hr : 1 ≤ r) (hdim : 2 * r ≤ n) :
    r = 1 := by
  omega

/-- Theorem 1 (Complete Dephasing Bound):
    For any a, b >= 0 with a + b <= S, 4 * a * b <= S^2
    (certifying max_k sqrt(x_k y_k) <= 1/2 and hence gamma(Delta_n) = 1/2). -/
private theorem sq_le_sq_of_nonneg (u S : Int) (hu : 0 ≤ u) (h : u ≤ S) : u * u ≤ S * S := by
  have hp : 0 ≤ (S - u) * (S + u) := Int.mul_nonneg (by omega) (by omega)
  have hcomm : u * S = S * u := Int.mul_comm u S
  have hid : (S - u) * (S + u) = S * S - u * u := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm]
    omega
  omega

theorem thm1_dephasing_product_bound (a b S : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hsum : a + b ≤ S) :
    4 * a * b ≤ S * S := by
  have h1 : 4 * a * b ≤ (a + b) * (a + b) := amgm_sq a b
  have h2 : (a + b) * (a + b) ≤ S * S := sq_le_sq_of_nonneg (a + b) S (by omega) hsum
  omega

/-- Theorem 1 (Werner-Holevo Gap Lower Bound):
    For all n >= 3, gamma(Phi_WH^(n)) = (n - 2) / (n - 1) >= 1/2. -/
theorem thm1_wh_gap_ge_half (n : Nat) (hn : 3 ≤ n) :
    n - 1 ≤ 2 * (n - 2) := by
  omega

-- ============================================================================
-- Section 2: Theorem 2 — Dimension-Free Near-Unitary Renyi-2 Additivity Bounds
-- ============================================================================

/-- Theorem 2, Case 1: 1 - sum p_a^2 >= 2*delta*(1-delta) >= (3/2)*delta for delta <= 1/4. -/
theorem thm2_case1_ent_lb (M d : Int) (hd0 : 0 ≤ d) (hd : 4 * d ≤ M) :
    3 * d * M ≤ 4 * d * (M - d) := by
  have h : 0 ≤ d * (M - 4 * d) := Int.mul_nonneg hd0 (by omega)
  have h1 : 4 * d * (M - d) = 4 * (d * M) - 4 * (d * d) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have h2 : d * (M - 4 * d) = d * M - 4 * (d * d) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have h3 : 3 * d * M = 3 * (d * M) := Int.mul_assoc 3 d M
  omega

/-- Theorem 2, Case 1: 1 - p_1^2 = delta*(2 - delta) <= 2*delta. -/
theorem thm2_case1_one_minus_p1_sq (M d : Int) :
    M * M - (M - d) * (M - d) ≤ 2 * d * M := by
  have h : 0 ≤ d * d := sq_nonneg d
  have hcomm : M * d = d * M := Int.mul_comm M d
  have h1 : (M - d) * (M - d) = M * M - M * d - d * M + d * d := by
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  have h2 : 2 * d * M = 2 * (d * M) := Int.mul_assoc 2 d M
  omega

/-- Theorem 2, Case 1: Exact algebraic certificate for ||R||_1^2 <= 5*delta
    via (1 + 3*delta)^2 - 16*delta*(1 - delta) = (1 - 5*delta)^2 >= 0. -/
theorem thm2_case1_R1_sq_identity (M d : Int) :
    16 * d * (M - d) ≤ (M + 3 * d) * (M + 3 * d) := by
  have h : 0 ≤ (M - 5 * d) * (M - 5 * d) := sq_nonneg (M - 5 * d)
  have hMd : M * d = d * M := Int.mul_comm M d
  have h1 : (M + 3 * d) * (M + 3 * d) = M * M + 6 * (d * M) + 9 * (d * d) := by
    have ha : M * (3 * d) = 3 * (d * M) := by rw [Int.mul_left_comm, hMd]
    have hb : 3 * d * M = 3 * (d * M) := Int.mul_assoc 3 d M
    have hc : 3 * d * (3 * d) = 9 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_left_comm d 3 d, ← Int.mul_assoc]; rfl
    simp only [Int.mul_add, Int.add_mul]
    omega
  have h2 : (M - 5 * d) * (M - 5 * d) = M * M - 10 * (d * M) + 25 * (d * d) := by
    have ha : M * (5 * d) = 5 * (d * M) := by rw [Int.mul_left_comm, hMd]
    have hb : 5 * d * M = 5 * (d * M) := Int.mul_assoc 5 d M
    have hc : 5 * d * (5 * d) = 25 * (d * d) := by
      rw [Int.mul_assoc, Int.mul_left_comm d 5 d, ← Int.mul_assoc]; rfl
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  have h3 : 16 * d * (M - d) = 16 * (d * M) - 16 * (d * d) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  omega

/-- Theorem 2, Case 1: Squared AM-GM certificate for
    (1/4)*Delta_1 + 80*eps^2*delta*nu_2 >= 4*sqrt(5)*eps*sqrt(nu_2*Delta_1*delta). -/
theorem thm2_case1_amgm_sq (M e d D nu : Int) :
    1280 * (e * e) * d * nu * D * (M * M) ≤
      (M * M * D + 320 * (e * e) * d * nu) * (M * M * D + 320 * (e * e) * d * nu) := by
  have h := amgm_sq (M * M * D) (320 * (e * e) * d * nu)
  have hid : 4 * (M * M * D) * (320 * (e * e) * d * nu) = 1280 * (e * e) * d * nu * D * (M * M) := by
    ac_rfl
  omega

/-- Theorem 2, Case 1 (active bound): exact trace norm ||R||_1^2 = 4*delta - 3*delta^2
    satisfies 0 <= 4*delta - 3*delta^2 <= 4*delta (scaled by M^2, d = M*delta). -/
theorem thm2_case1_R1_trace_norm_exact (M d : Int) (hd0 : 0 ≤ d) (hd : 3 * d ≤ 4 * M) :
    0 ≤ 4 * (d * M) - 3 * (d * d) ∧ 4 * (d * M) - 3 * (d * d) ≤ 4 * (d * M) := by
  have h1 : 0 ≤ d * (4 * M - 3 * d) := Int.mul_nonneg hd0 (by omega)
  have h2 : d * (4 * M - 3 * d) = 4 * (d * M) - 3 * (d * d) := by
    rw [Int.mul_sub, Int.mul_left_comm d 4 M, Int.mul_left_comm d 3 d]
  have h3 : 0 ≤ d * d := sq_nonneg d
  have hl : 0 ≤ 4 * (d * M) - 3 * (d * d) := by omega
  have hr : 4 * (d * M) - 3 * (d * d) ≤ 4 * (d * M) := by omega
  exact ⟨hl, hr⟩

/-- Theorem 2, Case 1 (active bound): squared AM-GM certificate for
    3*sqrt(5)*eps*sqrt(nu_1*Delta_1*delta) <= (1/4)*Delta_1 + 45*eps^2*delta*nu_1,
    cleared by 16: 720*x*D <= (D + 180*x)^2 with x = eps^2*delta*nu_1. -/
theorem thm2_case1_amgm_sq_exact (e d nu D : Int) :
    720 * ((e * e * d * nu) * D) ≤
      (D + 180 * (e * e * d * nu)) * (D + 180 * (e * e * d * nu)) := by
  have h := amgm_sq D (180 * (e * e * d * nu))
  have hid : 4 * D * (180 * (e * e * d * nu)) = 4 * (180 * ((e * e * d * nu) * D)) := by
    rw [Int.mul_assoc 4 D (180 * (e * e * d * nu)), Int.mul_comm D (180 * (e * e * d * nu)),
      Int.mul_assoc 180 (e * e * d * nu) D]
  omega

/-- Theorem 2, Case 1: Delta_1 damping coefficient p_1^2 - eps - 1/4 >= 1/4
    for 0 < M, g <= M, 16*e <= g, 4*d <= M. -/
theorem thm2_case1_delta1_coeff (M g e d : Int)
    (hM : 0 < M) (hgM : g ≤ M) (he : 16 * e ≤ g) (hd : 4 * d ≤ M) :
    M * M ≤ 4 * ((M - d) * (M - d)) - 4 * (e * M) - M * M := by
  have hp1 : 0 ≤ (4 * (M - d) - 3 * M) * (4 * (M - d) + 3 * M) :=
    Int.mul_nonneg (by omega) (by omega)
  have hcomm : 4 * (M - d) * (3 * M) = 3 * M * (4 * (M - d)) :=
    Int.mul_comm (4 * (M - d)) (3 * M)
  have ha : 4 * (M - d) * (4 * (M - d)) = 16 * ((M - d) * (M - d)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (M - d) 4 (M - d), ← Int.mul_assoc]; rfl
  have hb : 3 * M * (3 * M) = 9 * (M * M) := by
    rw [Int.mul_assoc, Int.mul_left_comm M 3 M, ← Int.mul_assoc]; rfl
  have hsq : 9 * (M * M) ≤ 16 * ((M - d) * (M - d)) := by
    have hid : (4 * (M - d) - 3 * M) * (4 * (M - d) + 3 * M) =
        4 * (M - d) * (4 * (M - d)) - 3 * M * (3 * M) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm]
      omega
    omega
  have hp2 : 0 ≤ (M - 16 * e) * M := Int.mul_nonneg (by omega) (by omega)
  have heM : 16 * (e * M) ≤ M * M := by
    have hid : (M - 16 * e) * M = M * M - 16 * (e * M) := by
      rw [Int.sub_mul, Int.mul_assoc]
    omega
  omega

/-- Theorem 2, Case 1: delta damping coefficient (3/2)*gamma - 16*eps - 80*eps^2 >= (3/16)*gamma
    for 0 <= g <= M and 0 <= 16*e <= g. -/
theorem thm2_case1_delta_coeff (M g e : Int)
    (hg0 : 0 ≤ g) (hgM : g ≤ M) (he0 : 0 ≤ e) (he : 16 * e ≤ g) :
    3 * (g * M) ≤ 24 * (g * M) - 256 * (e * M) - 1280 * (e * e) := by
  have hp1 : 0 ≤ (g - 16 * e) * M := Int.mul_nonneg (by omega) (by omega)
  have h1 : 16 * (e * M) ≤ g * M := by
    have hid : (g - 16 * e) * M = g * M - 16 * (e * M) := by
      rw [Int.sub_mul, Int.mul_assoc]
    omega
  have hp2 : 0 ≤ (g - 16 * e) * (g + 16 * e) := Int.mul_nonneg (by omega) (by omega)
  have hcomm : g * (16 * e) = 16 * e * g := Int.mul_comm g (16 * e)
  have he2 : 256 * (e * e) ≤ g * g := by
    have hc : 16 * e * (16 * e) = 256 * (e * e) := by
      rw [Int.mul_assoc, Int.mul_left_comm e 16 e, ← Int.mul_assoc]; rfl
    have hid : (g - 16 * e) * (g + 16 * e) = g * g - 16 * e * (16 * e) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm]
      omega
    omega
  have hp3 : 0 ≤ g * (M - g) := Int.mul_nonneg hg0 (by omega)
  have hg2 : g * g ≤ g * M := by
    have hid : g * (M - g) = g * M - g * g := Int.mul_sub g M g
    omega
  omega

/-- Theorem 2, Case 1 (exact sharper margin):
    (3/2)*gamma - 14*eps - 49*eps^2 >= (111/256)*gamma for 0 <= g <= M, 0 <= 16*e <= g. -/
theorem thm2_case1_delta_coeff_exact (M g e : Int)
    (hg0 : 0 ≤ g) (hgM : g ≤ M) (he0 : 0 ≤ e) (he : 16 * e ≤ g) :
    111 * (g * M) ≤ 384 * (g * M) - 3584 * (e * M) - 12544 * (e * e) := by
  have hp1 : 0 ≤ (g - 16 * e) * M := Int.mul_nonneg (by omega) (by omega)
  have h1 : 16 * (e * M) ≤ g * M := by
    have hid : (g - 16 * e) * M = g * M - 16 * (e * M) := by rw [Int.sub_mul, Int.mul_assoc]
    omega
  have hp2 : 0 ≤ (g - 16 * e) * (g + 16 * e) := Int.mul_nonneg (by omega) (by omega)
  have hcomm : g * (16 * e) = 16 * e * g := Int.mul_comm g (16 * e)
  have he2 : 256 * (e * e) ≤ g * g := by
    have hc : 16 * e * (16 * e) = 256 * (e * e) := by
      rw [Int.mul_assoc, Int.mul_left_comm e 16 e, ← Int.mul_assoc]; rfl
    have hid : (g - 16 * e) * (g + 16 * e) = g * g - 16 * e * (16 * e) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm]; omega
    omega
  have hp3 : 0 ≤ g * (M - g) := Int.mul_nonneg hg0 (by omega)
  have hg2 : g * g ≤ g * M := by
    have hid : g * (M - g) = g * M - g * g := Int.mul_sub g M g
    omega
  omega

/-- Theorem 2, Case 2 (delta > 1/4, including exact +eps^2 term):
    gamma/4 - 3*eps - eps^2 >= (15/256)*gamma for 0 <= g <= M and 0 <= 16*e <= g. -/
theorem thm2_case2_margin (M g e : Int)
    (hg0 : 0 ≤ g) (hgM : g ≤ M) (he0 : 0 ≤ e) (he : 16 * e ≤ g) :
    15 * (g * M) ≤ 64 * (g * M) - 768 * (e * M) - 256 * (e * e) := by
  have hp1 : 0 ≤ (g - 16 * e) * M := Int.mul_nonneg (by omega) (by omega)
  have h1 : 16 * (e * M) ≤ g * M := by
    have hid : (g - 16 * e) * M = g * M - 16 * (e * M) := by rw [Int.sub_mul, Int.mul_assoc]
    omega
  have hp2 : 0 ≤ (g - 16 * e) * (g + 16 * e) := Int.mul_nonneg (by omega) (by omega)
  have hcomm : g * (16 * e) = 16 * e * g := Int.mul_comm g (16 * e)
  have he2 : 256 * (e * e) ≤ g * g := by
    have hc : 16 * e * (16 * e) = 256 * (e * e) := by
      rw [Int.mul_assoc, Int.mul_left_comm e 16 e, ← Int.mul_assoc]; rfl
    have hid : (g - 16 * e) * (g + 16 * e) = g * g - 16 * e * (16 * e) := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm]; omega
    omega
  have hp3 : 0 ≤ g * (M - g) := Int.mul_nonneg hg0 (by omega)
  have hg2 : g * g ≤ g * M := by
    have hid : g * (M - g) = g * M - g * g := Int.mul_sub g M g
    omega
  omega

-- ============================================================================
-- Section 3: Theorem 3 — Choi-Purity Quadratic Branch, RFZ R_n Equivalence,
-- Universal Criterion gamma >= sqrt(512/n), and Exact Sharp Thresholds
-- ============================================================================

/-- Theorem 3 (Quadratic Upper-Branch Selection):
    If 2*eta <= M and lam1 >= M - eta (from lam1 >= sum lam_i^2 = 1 - eta),
    then 2*lam1 >= M (ruling out the lower root of 2*t*(1-t) = eta). -/
theorem thm3_choi_upper_branch (M eta lam1 : Int) (heta : 2 * eta ≤ M) (hlam : M - eta ≤ lam1) :
    M ≤ 2 * lam1 := by
  omega

/-- Theorem 3 (Exact Algebraic Equivalence of RFZ Eq. (25) Region R_n):
    Homogenizing x1, x2 by M > 0, the RFZ condition
      n^2 * M^2 - (n^2 + 1) * M * (x2 - x1) <= n^2 * x1 * x2
    is identically equivalent to
      ((n^2 + 1) * M + n^2 * x1) * (M - x2) <= M * (M - x1). -/
theorem thm3_rfz_Rn_equivalence (n M x1 x2 : Int) :
    (n * n * M * M - (n * n + 1) * M * (x2 - x1) ≤ n * n * x1 * x2) ↔
      (((n * n + 1) * M + n * n * x1) * (M - x2) ≤ M * (M - x1)) := by
  let N : Int := n * n
  have hx1M : x1 * M = M * x1 := Int.mul_comm x1 M
  have hL :
      N * M * M - (N + 1) * M * (x2 - x1) - N * x1 * x2 =
      N * (M * M) - N * (M * x2) + N * (M * x1) - M * x2 + M * x1 - N * (x1 * x2) := by
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
    omega
  have hR :
      ((N + 1) * M + N * x1) * (M - x2) - M * (M - x1) =
      N * (M * M) - N * (M * x2) + N * (M * x1) - M * x2 + M * x1 - N * (x1 * x2) := by
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
    rw [hx1M]
    omega
  change (N * M * M - (N + 1) * M * (x2 - x1) ≤ N * x1 * x2) ↔
         (((N + 1) * M + N * x1) * (M - x2) ≤ M * (M - x1))
  constructor
  · intro h; omega
  · intro h; omega

/-- Theorem 3 (Universal Upper Bound eta_*(n, x1) <= eta_max(n) on R_n):
    For all n and x1 >= M / n^2 (i.e. M <= n^2 * x1),
    (M - x1) / ((n^2 + 1)*M + n^2*x1) <= (n^2 - 1) / (n^2 * (n^2 + 2)). -/
theorem thm3_eta_star_le_eta_max (n M x1 : Int) (hx1 : M ≤ n * n * x1) :
    n * n * (n * n + 2) * (M - x1) ≤ (n * n - 1) * ((n * n + 1) * M + n * n * x1) := by
  let N : Int := n * n
  have hN0 : 0 ≤ N := sq_nonneg n
  have hNx1 : M ≤ N * x1 := hx1
  have hp : 0 ≤ (2 * N + 1) * (N * x1 - M) := Int.mul_nonneg (by omega) (by omega)
  have h1 : N * (N + 2) * (M - x1) =
      N * (N * M) - N * (N * x1) + 2 * (N * M) - 2 * (N * x1) := by
    have ha : N * (2 * M) = 2 * (N * M) := Int.mul_left_comm N 2 M
    have hb : N * (2 * x1) = 2 * (N * x1) := Int.mul_left_comm N 2 x1
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc]
    omega
  have h2 : (N - 1) * ((N + 1) * M + N * x1) =
      N * (N * M) + N * (N * x1) - M - N * x1 := by
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul]
    omega
  have h3 : (2 * N + 1) * (N * x1 - M) =
      2 * (N * (N * x1)) - 2 * (N * M) + N * x1 - M := by
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc]
    omega
  change N * (N + 2) * (M - x1) ≤ (N - 1) * ((N + 1) * M + N * x1)
  omega

/-- Theorem 3 (Key Rational Gap Identity for the Universal gamma >= sqrt(512/n) Rule):
    (2*n^2 - 1)/(2*n^4) - (n^2 - 1)/(n^2*(n^2 + 2)) = (5*n^2 - 2)/(2*n^4*(n^2 + 2)) > 0
    for all n >= 1. -/
theorem thm3_universal_512_identity (n : Int) (hn : 1 ≤ n) :
    2 * (n * n) * (n * n - 1) < (2 * (n * n) - 1) * (n * n + 2) := by
  let N : Int := n * n
  have hN1 : 1 ≤ N := by
    have hp : 0 ≤ (n - 1) * (n + 1) := Int.mul_nonneg (by omega) (by omega)
    have hid : (n - 1) * (n + 1) = n * n - 1 := by
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    omega
  have hL : 2 * N * (N - 1) = 2 * (N * N) - 2 * N := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_one]
  have hR : (2 * N - 1) * (N + 2) = 2 * (N * N) + 3 * N - 2 := by
    have h2 : 2 * N * 2 = 4 * N := by
      rw [Int.mul_comm (2 * N) 2, ← Int.mul_assoc]; rfl
    simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_assoc]
    have h2' : 2 * (N * 2) = 4 * N := by rw [← Int.mul_assoc, h2]
    omega
  change 2 * N * (N - 1) < (2 * N - 1) * (N + 2)
  omega

/-- Theorem 3 (Monotonicity of t -> 2*t*(1-t) on [0, 1/2], cleared denominators):
    If a <= b and 2*b <= D, then 2*a*(D - a) <= 2*b*(D - b). -/
theorem thm3_quad_mono (a b D : Int) (hab : a ≤ b) (hb : 2 * b ≤ D) :
    2 * a * (D - a) ≤ 2 * b * (D - b) := by
  have hp : 0 ≤ 2 * (b - a) * (D - a - b) := Int.mul_nonneg (by omega) (by omega)
  have hba : b * a = a * b := Int.mul_comm b a
  have h1 : 2 * (b - a) * (D - a - b) =
      2 * (b * D) - 2 * (b * b) - 2 * (a * D) + 2 * (a * a) := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega
  have h2 : 2 * b * (D - b) = 2 * (b * D) - 2 * (b * b) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  have h3 : 2 * a * (D - a) = 2 * (a * D) - 2 * (a * a) := by
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  omega

/-- Theorem 3 (Exact Threshold for gamma = 1 on R_n: ALL n >= 512):
    2*u*(1 - u) >= eta_max(n) where u = 1/(1024*n). -/
theorem thm3_gamma1_all_n_ge_512 (m : Nat) :
    let n : Int := (m : Int) + 512
    524288 * (n * n - 1) ≤ (n * n + 2) * (1024 * n - 1) := by
  dsimp only
  let x : Int := (m : Int)
  have hx : 0 ≤ x := Int.natCast_nonneg m
  have hx2 : 0 ≤ x * x := sq_nonneg x
  have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx hx2
  have hn2 : (x + 512) * (x + 512) = x * x + 1024 * x + 262144 := by
    rw [mul_lin]
    omega
  have hL : 524288 * ((x + 512) * (x + 512) - 1) =
      524288 * (x * x) + 536870912 * x + 137438429184 := by
    rw [hn2]
    omega
  have hR : ((x + 512) * (x + 512) + 2) * (1024 * (x + 512) - 1) =
      1024 * (x * (x * x)) + 1572863 * (x * x) + 805307392 * x + 137439739902 := by
    rw [hn2]
    have hA : (x * x + 1024 * x + 262146) * (1024 * x + 524287) =
        1024 * (x * (x * x)) + 1572863 * (x * x) + 805307392 * x + 137439739902 := by
      have hc1 : x * x * (1024 * x) = 1024 * (x * (x * x)) := by ac_rfl
      have hc2 : x * x * 524287 = 524287 * (x * x) := Int.mul_comm (x * x) 524287
      have hc3 : 1024 * x * (1024 * x) = 1048576 * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x 1024 x, ← Int.mul_assoc]; rfl
      have hc4 : 1024 * x * 524287 = 536869888 * x := by
        rw [Int.mul_comm (1024 * x) 524287, ← Int.mul_assoc]; rfl
      have hc5 : 262146 * (1024 * x) = 268437504 * x := by rw [← Int.mul_assoc]; rfl
      simp only [Int.add_mul, Int.mul_add]
      omega
    have heq1 : x * x + 1024 * x + 262144 + 2 = x * x + 1024 * x + 262146 := by omega
    have heq2 : 1024 * (x + 512) - 1 = 1024 * x + 524287 := by omega
    rw [heq1, heq2]
    exact hA
  change 524288 * ((x + 512) * (x + 512) - 1) ≤ ((x + 512) * (x + 512) + 2) * (1024 * (x + 512) - 1)
  rw [hL, hR]
  omega

/-- Negative control: gamma = 1 fails the R_n criterion at n = 511. -/
theorem thm3_gamma1_sharp_511_fails :
    (511 * 511 + 2) * (1024 * 511 - 1) < 524288 * (511 * 511 - 1) := by
  decide

/-- Theorem 3 (Exact Threshold for Complete Dephasing gamma = 1/2 on R_n: ALL n >= 2048):
    2*u*(1 - u) >= eta_max(n) where u = 1/(4096*n). -/
theorem thm3_dephasing_all_n_ge_2048 (m : Nat) :
    let n : Int := (m : Int) + 2048
    8388608 * (n * n - 1) ≤ (n * n + 2) * (4096 * n - 1) := by
  dsimp only
  let x : Int := (m : Int)
  have hx : 0 ≤ x := Int.natCast_nonneg m
  have hx2 : 0 ≤ x * x := sq_nonneg x
  have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx hx2
  have hn2 : (x + 2048) * (x + 2048) = x * x + 4096 * x + 4194304 := by
    rw [mul_lin]
    omega
  have hL : 8388608 * ((x + 2048) * (x + 2048) - 1) =
      8388608 * (x * x) + 34359738368 * x + 35184363700224 := by
    rw [hn2]
    omega
  have hR : ((x + 2048) * (x + 2048) + 2) * (4096 * (x + 2048) - 1) =
      4096 * (x * (x * x)) + 25165823 * (x * x) + 51539611648 * x + 35184384671742 := by
    rw [hn2]
    have hA : (x * x + 4096 * x + 4194306) * (4096 * x + 8388607) =
        4096 * (x * (x * x)) + 25165823 * (x * x) + 51539611648 * x + 35184384671742 := by
      have hc1 : x * x * (4096 * x) = 4096 * (x * (x * x)) := by ac_rfl
      have hc2 : x * x * 8388607 = 8388607 * (x * x) := Int.mul_comm (x * x) 8388607
      have hc3 : 4096 * x * (4096 * x) = 16777216 * (x * x) := by
        rw [Int.mul_assoc, Int.mul_left_comm x 4096 x, ← Int.mul_assoc]; rfl
      have hc4 : 4096 * x * 8388607 = 34359734272 * x := by
        rw [Int.mul_comm (4096 * x) 8388607, ← Int.mul_assoc]; rfl
      have hc5 : 4194306 * (4096 * x) = 17179877376 * x := by rw [← Int.mul_assoc]; rfl
      simp only [Int.add_mul, Int.mul_add]
      omega
    have heq1 : x * x + 4096 * x + 4194304 + 2 = x * x + 4096 * x + 4194306 := by omega
    have heq2 : 4096 * (x + 2048) - 1 = 4096 * x + 8388607 := by omega
    rw [heq1, heq2]
    exact hA
  change 8388608 * ((x + 2048) * (x + 2048) - 1) ≤ ((x + 2048) * (x + 2048) + 2) * (4096 * (x + 2048) - 1)
  rw [hL, hR]
  omega

/-- Negative control: complete dephasing gamma = 1/2 fails at n = 2047. -/
theorem thm3_dephasing_sharp_2047_fails :
    (2047 * 2047 + 2) * (4096 * 2047 - 1) < 8388608 * (2047 * 2047 - 1) := by
  decide

/-- Theorem 3 (Exact Threshold for Werner-Holevo Phi_WH^(n) on R_n: ALL n >= 514):
    2*u_n*(1 - u_n) >= eta_max(n) where u_n = (n-2)^2 / (1024*n*(n-1)^2).
    Universally quantified over all m : Nat (n = m + 514). -/
theorem thm3_wh_all_n_ge_514 (m : Nat) :
    let n : Int := (m : Int) + 514
    let a : Int := n - 2
    let b : Int := n - 1
    524288 * (n * n - 1) * ((b * b) * (b * b)) ≤
      ((n * n + 2) * (a * a)) * (1024 * n * (b * b) - a * a) := by
  dsimp only
  let x : Int := (m : Int)
  have hx1 : 0 ≤ x := Int.natCast_nonneg m
  have hx2 : 0 ≤ x * x := sq_nonneg x
  have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg hx1 hx2
  have hx4 : 0 ≤ (x * x) * (x * x) := Int.mul_nonneg hx2 hx2
  have hx5 : 0 ≤ x * ((x * x) * (x * x)) := Int.mul_nonneg hx1 hx4
  have hx6 : 0 ≤ (x * x) * ((x * x) * (x * x)) := Int.mul_nonneg hx2 hx4
  have hx7 : 0 ≤ (x * (x * x)) * ((x * x) * (x * x)) := Int.mul_nonneg hx3 hx4
  have ha : x + 514 - 2 = x + 512 := by omega
  have hb : x + 514 - 1 = x + 513 := by omega
  have hn2 : (x + 514) * (x + 514) = 1 * (x * x) + 1028 * x + 264196 := by
    rw [mul_lin]; omega
  have ha2 : (x + 512) * (x + 512) = 1 * (x * x) + 1024 * x + 262144 := by
    rw [mul_lin]; omega
  have hb2 : (x + 513) * (x + 513) = 1 * (x * x) + 1026 * x + 263169 := by
    rw [mul_lin]; omega
  have hb4 : ((x + 513) * (x + 513)) * ((x + 513) * (x + 513)) =
      1 * ((x * x) * (x * x)) + 2052 * (x * (x * x)) + 1579014 * (x * x) +
      540022788 * x + 69257922561 := by
    rw [hb2, mul_quad]; omega
  have hL :
      524288 * ((x + 514) * (x + 514) - 1) * (((x + 513) * (x + 513)) * ((x + 513) * (x + 513))) =
      0 * ((x * (x * x)) * ((x * x) * (x * x))) +
      524288 * ((x * x) * ((x * x) * (x * x))) +
      1614807040 * (x * ((x * x) * (x * x))) +
      2072334827520 * ((x * x) * (x * x)) +
      1418396864348160 * (x * (x * x)) +
      546082102892298240 * (x * x) +
      112128669708906921984 * x +
      9593210457818867957760 := by
    rw [hn2, hb4]
    have hfac : 524288 * (1 * (x * x) + 1028 * x + 264196 - 1) =
        0 * (x * (x * x)) + 524288 * (x * x) + 538968064 * x + 138514268160 := by
      have h1 : 1 * (x * x) + 1028 * x + 264196 - 1 = (x * x) + 1028 * x + 264195 := by omega
      rw [h1, Int.mul_add, Int.mul_add, ← Int.mul_assoc]
      omega
    rw [hfac, Int.mul_comm, mul_deg4_deg3]
    omega
  have hR1 : ((x + 514) * (x + 514) + 2) * ((x + 512) * (x + 512)) =
      1 * ((x * x) * (x * x)) + 2052 * (x * (x * x)) + 1579014 * (x * x) +
      540022784 * x + 69257920512 := by
    rw [hn2, ha2]
    have h1 : 1 * (x * x) + 1028 * x + 264196 + 2 = 1 * (x * x) + 1028 * x + 264198 := by omega
    rw [h1, mul_quad]; omega
  have hR2 : 1024 * (x + 514) * ((x + 513) * (x + 513)) - (x + 512) * (x + 512) =
      1024 * (x * (x * x)) + 1576959 * (x * x) + 809504768 * x + 138515056640 := by
    rw [hb2, ha2]
    have hm1 : 1024 * (x + 514) * (1 * (x * x) + 1026 * x + 263169) =
        (0 * (x * x) + 1024 * x + 526336) * (1 * (x * x) + 1026 * x + 263169) := by
      have h1 : 1024 * (x + 514) = 0 * (x * x) + 1024 * x + 526336 := by omega
      rw [h1]
    rw [hm1, mul_quad]
    omega
  have hR : (((x + 514) * (x + 514) + 2) * ((x + 512) * (x + 512))) *
      (1024 * (x + 514) * ((x + 513) * (x + 513)) - (x + 512) * (x + 512)) =
      1024 * ((x * (x * x)) * ((x * x) * (x * x))) +
      3678207 * ((x * x) * ((x * x) * (x * x))) +
      5662334972 * (x * ((x * x) * (x * x))) +
      4842642509818 * ((x * x) * (x * x)) +
      2484966158002176 * (x * (x * x)) +
      765085133194670080 * (x * x) +
      130865903388879486976 * x +
      9593264782488297799680 := by
    rw [hR1, hR2, mul_deg4_deg3]
    omega
  change 524288 * ((x + 514) * (x + 514) - 1) * (((x + 514 - 1) * (x + 514 - 1)) * ((x + 514 - 1) * (x + 514 - 1))) ≤
    (((x + 514) * (x + 514) + 2) * ((x + 514 - 2) * (x + 514 - 2))) *
      (1024 * (x + 514) * ((x + 514 - 1) * (x + 514 - 1)) - (x + 514 - 2) * (x + 514 - 2))
  rw [ha, hb, hL, hR]
  omega

/-- Negative control: Werner-Holevo fails the R_n criterion at n = 513. -/
theorem thm3_wh_sharp_513_fails :
    ((513 * 513 + 2) * (511 * 511)) * (1024 * 513 * (512 * 512) - 511 * 511) <
      524288 * (513 * 513 - 1) * ((512 * 512) * (512 * 512)) := by
  decide

-- ============================================================================
-- Section 4: Theorem 4 — Exact Werner-Holevo d = 3 Counterexample & Lifting
-- ============================================================================

/-- Theorem 4: Exact Renyi-5 non-additivity of Phi_WH^(3) on |Phi^+_3>:
    Tr(M^5) = (1/3)^5 + 8*(1/12)^5 = 43/10368 > 1/256 = (nu_5)^2 (ratio 86/81). -/
theorem thm4_wh3_q5_violation :
    10368 < 43 * 256 ∧ 43 * 256 * 81 = 10368 * 86 := by
  decide

/-- Negative control: At q = 4 < q_*, Phi_WH^(3) does NOT violate on |Phi^+_3>:
    (1/3)^4 + 8*(1/12)^4 = 33/2592 < 1/64 = (nu_4)^2. -/
theorem thm4_wh3_q4_no_violation :
    (12 * 12 * 12 * 12 / (3 * 3 * 3 * 3) + 8) * 64 < 12 * 12 * 12 * 12 := by
  decide

/-- Theorem 4: Exact q = infinity violation for Phi_WH^(3): 1/3 > 1/4. -/
theorem thm4_wh3_qinf_violation :
    (3 : Nat) < 4 := by
  decide

/-- Theorem 4 (Universal Lifted Map-Entropy Separation for ALL k >= 2):
    For every n = 3*k + r with k >= 2, the padding terms cancel identically and
    Tr(J(tilde_Phi_1^(n))^5) < Tr(J(tilde_Phi_2^(n))^5) reduces to 1 < k^8. -/
theorem thm4_lifted_q5_strict_separation (k : Nat) (hk : 2 ≤ k) :
    1 < k * k * k * k * k * k * k * k := by
  have h2 : 4 ≤ k * k := Nat.mul_le_mul hk hk
  have h4 : 16 ≤ (k * k) * (k * k) := Nat.mul_le_mul h2 h2
  have h8 : 256 ≤ ((k * k) * (k * k)) * ((k * k) * (k * k)) := Nat.mul_le_mul h4 h4
  have hmul : ((k * k) * (k * k)) * ((k * k) * (k * k)) = k * k * k * k * k * k * k * k := by
    ac_rfl
  omega

/-- Negative control: For k = 1, 1 = k^8, so lifted map entropies coincide. -/
theorem thm4_lifted_q5_equal_k1 :
    1 = 1 * 1 * 1 * 1 * 1 * 1 * 1 * 1 := by
  decide


-- ============================================================================
-- Section 5: Theorem 3 (Unconditional Complementary-Channel t <= 1/7 & All n >= 2
-- RFZ Certification, Wedge Concavity) and Theorem 4 (Exact WH3 Global Optimality)
-- ============================================================================

/-- Theorem 3(a) (Exact Complementary-Channel Cancellation):
    3*t*(1+t) - (1 - 4*t + 3*t^2) = 7*t - 1 <= 0 whenever t <= 1/7 (scaled by M >= 0). -/
theorem thm3_comp_cancellation (M t : Int) (hM : 0 ≤ M) (ht : 7 * t ≤ M) :
    3 * t * (M + t) ≤ M * M - 4 * (t * M) + 3 * (t * t) := by
  have hp : 0 ≤ M * (M - 7 * t) := Int.mul_nonneg hM (by omega)
  have h1 : 3 * t * (M + t) = 3 * (t * M) + 3 * (t * t) := by
    rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  have h2 : M * (M - 7 * t) = M * M - 7 * (t * M) := by
    have hcomm : M * t = t * M := Int.mul_comm M t
    rw [Int.mul_sub, Int.mul_left_comm, hcomm]
  omega

/-- Theorem 3(c) (Unconditional RFZ R_n Certification for EVERY Integer n >= 2):
    49 * (n^2 - 1) < (14 * n - 2) * (n^2 + 2), i.e., 14*n^3 - 51*n^2 + 28*n + 45 > 0,
    certifying t_max(n) < 1/7 for all n >= 2 with zero gap hypothesis. -/
theorem thm3_rfz_unconditional_all_n_ge_2 (m : Nat) :
    let n : Int := (m : Int) + 2
    49 * (n * n - 1) < (14 * n - 2) * (n * n + 2) := by
  dsimp only
  let x : Int := (m : Int)
  have hn2 : (x + 2) * (x + 2) = x * x + 4 * x + 4 := by
    rw [mul_lin]; omega
  have hL : 49 * ((x + 2) * (x + 2) - 1) = 49 * (x * x) + 196 * x + 147 := by
    rw [hn2]; omega
  have hR : (14 * (x + 2) - 2) * ((x + 2) * (x + 2) + 2) =
      14 * (x * (x * x)) + 82 * (x * x) + 188 * x + 156 := by
    rw [hn2]
    have ha : 14 * (x + 2) - 2 = 14 * x + 26 := by omega
    have hb : x * x + 4 * x + 4 + 2 = x * x + 4 * x + 6 := by omega
    rw [ha, hb]
    have hc1 : 14 * x * (x * x) = 14 * (x * (x * x)) := Int.mul_assoc 14 x (x * x)
    have hc2 : 14 * x * (4 * x) = 56 * (x * x) := by
      rw [Int.mul_assoc, Int.mul_left_comm x 4 x, ← Int.mul_assoc]; rfl
    have hc3 : 14 * x * 6 = 84 * x := by
      rw [Int.mul_comm (14 * x) 6, ← Int.mul_assoc]; rfl
    have hc4 : 26 * (4 * x) = 104 * x := by rw [← Int.mul_assoc]; rfl
    simp only [Int.add_mul, Int.mul_add]
    omega
  change 49 * ((x + 2) * (x + 2) - 1) < (14 * (x + 2) - 2) * ((x + 2) * (x + 2) + 2)
  rw [hL, hR]
  by_cases hm : m = 0
  · subst hm; decide
  · have hx1 : 1 ≤ x := by omega
    have hx2 : 0 ≤ x * x := sq_nonneg x
    have hx3 : 0 ≤ x * (x * x) := Int.mul_nonneg (by omega) hx2
    have hq : 0 ≤ x * (33 * x - 8) := Int.mul_nonneg (by omega) (by omega)
    have hq_exp : x * (33 * x - 8) = 33 * (x * x) - 8 * x := by
      rw [Int.mul_sub, Int.mul_left_comm, Int.mul_comm x 8]
    omega

/-- Theorem 3(c) (Wedge Concavity Numerator Nonnegativity):
    For N >= 1 and 0 <= x <= M, (2*N + 1) * N * (N + 1) * x * (M^2 - x^2) >= 0,
    certifying f''(s) <= 0 on [0, 2 log n] and hence linear wedge containment inside R_n. -/
theorem thm3_wedge_concavity_num (N M x : Int) (hN : 1 ≤ N) (hx0 : 0 ≤ x) (hxM : x ≤ M) :
    0 ≤ (2 * N + 1) * N * (N + 1) * x * (M * M - x * x) := by
  have hdiff : M * M - x * x = (M - x) * (M + x) := by
    have hcomm : x * M = M * x := Int.mul_comm x M
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, hcomm]; omega
  have h1 : 0 ≤ (2 * N + 1) * N := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (2 * N + 1) * N * (N + 1) := Int.mul_nonneg h1 (by omega)
  have h3 : 0 ≤ (2 * N + 1) * N * (N + 1) * x := Int.mul_nonneg h2 hx0
  have h4 : 0 ≤ M * M - x * x := by
    rw [hdiff]; exact Int.mul_nonneg (by omega) (by omega)
  exact Int.mul_nonneg h3 h4

/-- Theorem 4(c) (Exact Global q = 5 Optimization Polynomial for Phi_WH^(3)):
    For all M, s with 0 <= s and 3*s <= M (representing s/M in [0, 1/3]),
      27 * (3*M^3 - 15*s*M^2 + 50*s^2*M - 5*s^3) <= 91 * M^3,
    certifying g(s) = 1 - 5*s + (50/3)*s^2 - (5/3)*s^3 <= 91/81 and max Tr(rho_out^5) = 43/10368. -/
theorem thm4_wh3_q5_max_poly (M s : Int) (hs0 : 0 ≤ s) (hs : 3 * s ≤ M) :
    27 * (3 * (M * (M * M)) - 15 * (s * (M * M)) + 50 * ((s * s) * M) - 5 * (s * (s * s))) ≤
      91 * (M * (M * M)) := by
  have hM0 : 0 ≤ M := by omega
  have hM2 : 0 ≤ M * M := sq_nonneg M
  have hfac1 : 0 ≤ M - 3 * s := by omega
  have hfac2 : 0 ≤ 10 * (M * M) + 15 * (s * (29 * M - 3 * s)) := by
    have ha : 0 ≤ s * (29 * M - 3 * s) := Int.mul_nonneg hs0 (by omega)
    omega
  have hp : 0 ≤ (M - 3 * s) * (10 * (M * M) + 15 * (s * (29 * M - 3 * s))) :=
    Int.mul_nonneg hfac1 hfac2
  have hinner : 10 * (M * M) + 15 * (s * (29 * M - 3 * s)) =
      10 * (M * M) + 435 * (s * M) - 45 * (s * s) := by
    have h1 : s * (29 * M - 3 * s) = 29 * (s * M) - 3 * (s * s) := by
      rw [Int.mul_sub, Int.mul_left_comm s 29 M, Int.mul_left_comm s 3 s]
    omega
  rw [hinner] at hp
  have hexp :
      (M - 3 * s) * (10 * (M * M) + 435 * (s * M) - 45 * (s * s)) =
      10 * (M * (M * M)) + 405 * (s * (M * M)) - 1350 * ((s * s) * M) + 135 * (s * (s * s)) := by
    have t1 : M * (10 * (M * M)) = 10 * (M * (M * M)) := by ac_rfl
    have t2 : M * (435 * (s * M)) = 435 * (s * (M * M)) := by ac_rfl
    have t3 : M * (45 * (s * s)) = 45 * ((s * s) * M) := by ac_rfl
    have t4 : (3 * s) * (10 * (M * M)) = 30 * (s * (M * M)) := by ac_rfl
    have t5 : (3 * s) * (435 * (s * M)) = 1305 * ((s * s) * M) := by ac_rfl
    have t6 : (3 * s) * (45 * (s * s)) = 135 * (s * (s * s)) := by ac_rfl
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    omega
  omega

/-- Theorem 4(c) (Exact Global q = infinity Eigenvalue Bound for Phi_WH^(3)):
    From Tr(D^2) = 2 >= L^2 + (2 - L)^2 / 2 (scaled by M >= 0, L >= 0),
    2*L^2 + (2*M - L)^2 <= 4*M^2 implies 3*L <= 4*M (i.e. L <= 4/3, max ||rho_out||_inf = 1/3). -/
theorem thm4_wh3_qinf_eigenvalue_bound (M L : Int) (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (htr : 2 * (L * L) + (2 * M - L) * (2 * M - L) ≤ 4 * (M * M)) :
    3 * L ≤ 4 * M := by
  have h1 : (2 * M - L) * (2 * M - L) = 4 * (M * M) - 4 * (L * M) + L * L := by
    have hML : M * L = L * M := Int.mul_comm M L
    have ha : (2 * M) * (2 * M) = 4 * (M * M) := by
      rw [Int.mul_assoc, Int.mul_left_comm M 2 M, ← Int.mul_assoc]; rfl
    have hb : (2 * M) * L = 2 * (L * M) := by rw [Int.mul_assoc, hML]
    have hc : L * (2 * M) = 2 * (L * M) := by rw [Int.mul_left_comm]
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  have h2 : 3 * (L * L) ≤ 4 * (L * M) := by omega
  by_cases hgt : 3 * L ≤ 4 * M
  · exact hgt
  · have hpos : 0 < 3 * L - 4 * M := by omega
    have hLpos : 0 < L := by
      by_cases hz : L = 0
      · subst hz; omega
      · omega
    have hmul : 0 < L * (3 * L - 4 * M) := Int.mul_pos hLpos hpos
    have hexp : L * (3 * L - 4 * M) = 3 * (L * L) - 4 * (L * M) := by
      rw [Int.mul_sub, Int.mul_left_comm L 3 L, Int.mul_left_comm L 4 M]
    omega

end NearUnitaryRFZ
