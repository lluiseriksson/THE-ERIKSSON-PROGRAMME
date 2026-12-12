/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-7YF9V9MV4A87E8ZH/
  Paper: Exponential Slowing Down Without Topology: Exact Harmonic-Potential Fisher-Harmonic-Mean Lower Bounds, All-Rank U(N) Open-Box Barriers, and Thermodynamic-Limit T_L^2 Freezing in 2D Lattice Yang-Mills Theory
  Source: papers/2026/12/7Y/ARR-2026-7YF9V9MV4A87E8ZH/src/lean/YM2DOpenBoxHarmonicLSI.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM2DOpenBoxHarmonicLSI.lean
  Standalone pure-Init Lean 4.36.0 formalization (0 external imports, 0 sorry, 0 Classical.choice)
  Companion discrete algebraic, lattice-incidence, and cleared-denominator integer checks for:
    "Exponential Slowing Down Without Topology: Exact Harmonic-Potential Fisher-Harmonic-Mean
     Lower Bounds, All-Rank U(N) Open-Box Barriers, and Thermodynamic-Limit T_L^2 Freezing
     in 2D Lattice Yang-Mills Theory"
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Verification Scope Boundary:
  This file certifies 24 universal `Nat` combinatorial, lattice-incidence, Weyl dimension-counting,
  Lagrange multiplicity, and cleared-denominator integer inequalities (over `Nat`). Any real-number
  or transcendental bracket parameter appears explicitly as a free `Nat` hypothesis and is
  discharged one-to-one by the 50-digit outward-rounded `mpmath.iv` verifier
  `scripts/verify_zero_float.py`. Lean certifies NO real-number or transcendental inequality.
-/

namespace YM2DOpenBoxHarmonicLSI

/-! ## Section 1: Open-Box and Periodic-Torus Lattice Incidence Identities -/

/-- On an open box `Lambda_L = {0,...,L}^2` (`L >= 1`), there are `2*L*(L+1)` edges:
    `4*L` boundary edges (each incident to 1 plaquette) and `2*L*(L-1)` interior edges
    (each incident to 2 plaquettes). -/
theorem open_box_edge_partition (L : Nat) (hL : 1 ≤ L) :
    4 * L + 2 * L * (L - 1) = 2 * L * (L + 1) := by
  have h1 : 2 * L * (L - 1) + 2 * L = 2 * L * L := by
    have : (L - 1) + 1 = L := Nat.sub_add_cancel hL
    calc
      2 * L * (L - 1) + 2 * L = 2 * L * ((L - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 2 * L * L := by rw [this]
  have h2 : 2 * L * (L + 1) = 2 * L * L + 2 * L := by rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Exact open-box plaquette-edge incidence count: `1 * (4*L) + 2 * (2*L*(L-1)) = 4*L^2`,
    matching the 4 boundary edges of each of the `L^2` unit plaquettes. -/
theorem open_box_plaquette_edge_incidence (L : Nat) (hL : 1 ≤ L) :
    4 * L + 2 * (2 * L * (L - 1)) = 4 * (L * L) := by
  have h1 : (L - 1) + 1 = L := Nat.sub_add_cancel hL
  have h2 : 4 * L * (L - 1) + 4 * L = 4 * L * L := by
    calc
      4 * L * (L - 1) + 4 * L = 4 * L * ((L - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 4 * L * L := by rw [h1]
  have h3 : 2 * (2 * L * (L - 1)) = 4 * L * (L - 1) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have h4 : 4 * (L * L) = 4 * L * L := by rw [Nat.mul_assoc]
  omega

/-- On a periodic torus `T_L^2 = (Z/LZ)^2`, every one of the `2*L^2` edges lies on 2 plaquettes
    and every one of the `L^2` plaquettes has 4 boundary edges: `4*L^2 = 2*(2*L^2)`. -/
theorem torus_plaquette_edge_incidence (L : Nat) :
    4 * (L * L) = 2 * (2 * (L * L)) := by
  omega

/-- For every `L >= 1`, the open-box Dirichlet energy denominator `(L+1)^2` satisfies
    `(L+1)^2 <= 4*L^2`, so `1/L^2 <= 4/(L+1)^2`. -/
theorem open_box_L_plus_one_sq_le_4L_sq (L : Nat) (hL : 1 ≤ L) :
    (L + 1) * (L + 1) ≤ 4 * (L * L) := by
  have h1 : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : 2 * L ≤ 2 * (L * L) := by
    have : L ≤ L * L := Nat.le_mul_of_pos_right L (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)
    omega
  have h3 : 1 ≤ L * L := Nat.mul_pos hL hL
  omega

/-- For every `L >= 1`, `L^2 <= (L+1)^2` (used in super-critical `L >= I_0(beta)` transitions). -/
theorem sq_le_succ_sq (L : Nat) :
    L * L ≤ (L + 1) * (L + 1) := by
  have h1 : (L + 1) * (L + 1) = L * L + 2 * L + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-! ## Section 2: Harmonic-Potential Moment & Cramér-Rao Cancellation Algebra -/

/-- Exact discrete shadow of the harmonic-potential derivative variance identity:
    if `E[1 - h'] = kappa = p/q` and `E[(1 - h')^2] = kappa = p/q`, then `q^2 * Var(h') = p*(q - p)`. -/
theorem harmonic_deriv_variance_nat (p q : Nat) :
    p * q - p * p = p * (q - p) := by
  rw [Nat.mul_sub_left_distrib]

/-- Exact discrete shadow of the Cramér-Rao cancellation in Theorem 1.1:
    dividing `(1 - kappa)^2 = ((q - p)/q)^2` by the denominator
    `(1 - kappa)^2 * lam + 4 * kappa * (1 - kappa)` cancels one factor of `(q - p)`. -/
theorem cramer_rao_factor_cancellation (p q lam : Nat) :
    (q - p) * ((q - p) * lam + 4 * p * q) =
      (q - p) * (q - p) * lam + 4 * p * q * (q - p) := by
  rw [Nat.mul_add]
  have h1 : (q - p) * ((q - p) * lam) = (q - p) * (q - p) * lam := by rw [Nat.mul_assoc]
  have h2 : (q - p) * (4 * p * q) = 4 * p * q * (q - p) := Nat.mul_comm _ _
  rw [h1, h2]

/-- Helper: `2 * (a * b) <= a * a + b * b` in pure `Nat` (AM-GM). -/
private theorem am_gm_nat (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have hd : b = a + (b - a) := (Nat.add_sub_cancel' h).symm
    generalize b - a = d at hd
    subst hd
    have h1 : 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
    have h2 : (a + d) * (a + d) = a * a + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : d * a = a * d := Nat.mul_comm d a
      omega
    omega
  · have h' : b ≤ a := Nat.le_of_not_ge h
    have hd : a = b + (a - b) := (Nat.add_sub_cancel' h').symm
    generalize a - b = d at hd
    subst hd
    have h1 : 2 * ((b + d) * b) = 2 * (b * b) + 2 * (d * b) := by
      rw [Nat.add_mul, Nat.mul_add]
    have h2 : (b + d) * (b + d) = b * b + 2 * (d * b) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have : b * d = d * b := Nat.mul_comm b d
      omega
    omega

/-- Elementary 2-term Young/Cauchy-Schwarz bound `(a + b)^2 <= 2*a^2 + 2*b^2` in pure `Nat`
    (used for the torus edge difference `(e^{-beta cos theta_+} - e^{-beta cos theta_-})^2`). -/
theorem two_term_sq_bound (a b : Nat) :
    (a + b) * (a + b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have hab : 2 * (a * b) ≤ a * a + b * b := am_gm_nat a b
  have hexp : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have : b * a = a * b := Nat.mul_comm b a
    omega
  omega

/-! ## Section 3: Lagrange-Multiplier Maximality & Weyl Dimension Counting for `U(N)` -/

/-- At any critical point of `sum cos(psi_j)` with `r <= N - 1` angles at `alpha` and `N - r`
    at `pi - alpha`, the net multiplicity satisfies `2*r + 2 <= 2*N` (so `2r - N <= N - 2`). -/
theorem lagrange_suboptimal_multiplicity (N r : Nat) (hr : r + 1 ≤ N) :
    2 * r + 2 ≤ 2 * N := by
  omega

/-- Cleared-denominator Lagrange dominance for every `N >= 3`:
    if `pi^2 <= pi2_hi / 100` with `pi2_hi <= 1000` (discharged in C04: `pi^2 < 9.87 < 10`),
    then `N - pi^2/(2*N) > N - 2`, i.e., `pi2_hi < 400 * N` for all `N >= 3`. -/
theorem lagrange_dominance_all_N_ge_3 (N pi2_hi : Nat) (hN : 3 ≤ N) (hpi : pi2_hi ≤ 1000) :
    pi2_hi < 400 * N := by
  omega

/-- Exact Weyl integration power-of-beta counting for `U(N)`:
    `N` diagonal differentials plus `N*(N-1)` Vandermonde factors equals `N^2`
    (giving the exact `beta^{-N^2/2}` scaling of `Z_{U(N)}(beta)`). -/
theorem weyl_beta_exponent_un (N : Nat) (hN : 1 ≤ N) :
    N + N * (N - 1) = N * N := by
  have h1 : (N - 1) + 1 = N := Nat.sub_add_cancel hN
  calc
    N + N * (N - 1) = N * (N - 1) + N := Nat.add_comm _ _
    _ = N * ((N - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = N * N := by rw [h1]

/-! ## Section 4: Cleared-Denominator Integer Checks for Open-Box & Torus Constants
    (All real-number bracket hypotheses are free `Nat` parameters discharged in Python C02-C05.) -/

/-- Wilson `U(1)` sub-critical lower constant `> 1/30` (Theorem 1.2):
    if `1 - I_0(2)^{-2} >= fac_lo / 1000` (`fac_lo >= 807`) and `2*pi^2 + 4 <= den_hi / 1000`
    (`den_hi <= 23740`), then `fac_lo / den_hi > 1/30` (`30 * fac_lo > den_hi`). -/
theorem wilson_u1_subcritical_const_30 (fac_lo den_hi : Nat)
    (hf : 807 ≤ fac_lo) (hd : den_hi ≤ 23740) :
    den_hi < 30 * fac_lo := by
  omega

/-- Wilson `U(1)` super-critical lower constant `> 1/200` (Theorem 1.2):
    if `(1 - e^{-pi^2})^2 >= erf2_lo / 10000` (`erf2_lo >= 9998`) and `2*pi <= twopi_hi / 1000`
    (`twopi_hi <= 6284`), then `(1/30) * (erf2_lo/10000) / (twopi_hi/1000) > 1/200`
    (cleared: `300 * twopi_hi < 200 * erf2_lo`). -/
theorem wilson_u1_supercritical_const_200 (erf2_lo twopi_hi : Nat)
    (he : 9998 ≤ erf2_lo) (hp : twopi_hi ≤ 6284) :
    300 * twopi_hi < 200 * erf2_lo := by
  omega

/-- Wilson `U(1)` sharpened two-sided sub-critical constant ratio `< 38` (Theorem 1.2(i)):
    with `C_P^inv <= pi^2*(L+1)^2 / (8*beta)` and `>= (L+1)^2 / (30*beta)`,
    if `pi^2 <= pi2_hi / 100` (`pi2_hi <= 987`), then `(30 * pi^2) / 8 < 38`
    (cleared: `30 * pi2_hi < 38 * 800`). -/
theorem wilson_u1_two_sided_ratio_38 (pi2_hi : Nat) (hpi2 : pi2_hi ≤ 987) :
    30 * pi2_hi < 38 * 800 := by
  omega

/-- Heat-Kernel `U(N)` universal all-`N >= 1`, `beta >= 2N` constant `> 1/450` (Theorem 1.3(iii)):
    if `1 - kappa_ub >= one_minus_k_lo / 100` (`one_minus_k_lo >= 98`) and `C_kap <= C_hi`
    (`C_hi <= 99`), then `(one_minus_k_lo / 100) / (4 * C_hi) > 1/450`
    (cleared: `400 * C_hi < 450 * one_minus_k_lo`). -/
theorem hk_un_all_rank_const_450 (one_minus_k_lo C_hi : Nat)
    (hk : 98 ≤ one_minus_k_lo) (hC : C_hi ≤ 99) :
    400 * C_hi < 450 * one_minus_k_lo := by
  omega

/-- Wilson `U(2)` explicit all-`beta >= 6` lower constant `> 1/600` (Theorem 1.3(ii)):
    if `1 - kappa_u2(6) >= fac_lo / 100` (`fac_lo >= 80`) and `36*pi <= cap_hi / 100`
    (`cap_hi <= 11310`), then `(fac_lo / 100) / (4 * cap_hi / 100) > 1/600`
    (cleared: `4 * cap_hi < 600 * fac_lo`). -/
theorem wilson_u2_const_600 (fac_lo cap_hi : Nat)
    (hf : 80 ≤ fac_lo) (hc : cap_hi ≤ 11310) :
    4 * cap_hi < 600 * fac_lo := by
  omega

/-- Wilson `U(1)` vs. Heat-Kernel `U(1)` open-box barrier ratio `pi^2 / 4 > 2467/1000`:
    if `pi^2 >= pi2_lo / 1000` (`pi2_lo >= 9869`), then `4 * 2467 < pi2_lo`. -/
theorem hk_vs_wilson_u1_barrier_ratio (pi2_lo : Nat) (h : 9869 ≤ pi2_lo) :
    4 * 2467 < pi2_lo := by
  omega

/-- Wilson `U(1)` torus onset clearance against `c_0 = 1/200` (Theorem 1.2(iii) / 1.4(i)):
    for `beta >= 10`, `(1 - I_0(10)^{-2})^2 >= sq_lo / 10000` (`sq_lo >= 9999`),
    `(1 - e^{-5*pi^2})^2 >= erf2_lo / 10000` (`erf2_lo >= 9999`), and `2*pi <= twopi_hi / 1000`
    (`twopi_hi <= 6284`), we have `(sq_lo * erf2_lo) / (10 * twopi_hi) > 1/200`
    (cleared: `10 * twopi_hi * 100000 < 200 * sq_lo * erf2_lo`). -/
theorem torus_wilson_onset_clears_200 (sq_lo erf2_lo twopi_hi : Nat)
    (hs : 9999 ≤ sq_lo) (he : 9999 ≤ erf2_lo) (hp : twopi_hi ≤ 6284) :
    10 * twopi_hi * 100000 < 200 * sq_lo * erf2_lo := by
  have h1 : 9999 * 9999 ≤ sq_lo * erf2_lo := Nat.mul_le_mul hs he
  have h2 : 200 * (9999 * 9999) ≤ 200 * (sq_lo * erf2_lo) := Nat.mul_le_mul_left 200 h1
  have h3 : 200 * (sq_lo * erf2_lo) = 200 * sq_lo * erf2_lo := (Nat.mul_assoc 200 sq_lo erf2_lo).symm
  omega

/-! ## Section 5: Periodic-Torus All-Volume Thermodynamic-Limit Freezing `Nat` Shadows (Theorem 1.4) -/

/-- `Nat` integer shadow of the Zone-3 index clearance: for integer `beta >= 10` and `A >= 36*beta`,
    `A >= 360` and `2*beta < A - 5`. -/
theorem torus_zone3_denominator_clearance (A beta : Nat) (hb : 10 ≤ beta) (hA : 36 * beta ≤ A) :
    360 ≤ A ∧ 2 * beta < A - 5 := by
  refine ⟨by omega, by omega⟩

/-- `Nat` integer shadow of `y = (A - 2)/beta >= 35.8`: for integer `beta >= 10` and `A >= 36*beta`,
    `358 * beta <= 10 * (A - 2)`. -/
theorem torus_y_lower_bound_358 (A beta : Nat) (hb : 10 ≤ beta) (hA : 36 * beta ≤ A) :
    358 * beta ≤ 10 * (A - 2) := by
  omega

/-- `Nat` integer shadow of `(A - 1)/beta <= (A - 2)/beta + 1/10`: for integer `beta >= 10` and `A >= 36*beta`,
    `10 * (A - 1) <= 10 * (A - 2) + beta`. -/
theorem torus_y_plus_tenth (A beta : Nat) (hb : 10 ≤ beta) (hA : 36 * beta ≤ A) :
    10 * (A - 1) ≤ 10 * (A - 2) + beta := by
  omega

/-- Torus variance floor clearance `>= 4/5` (Theorem 1.4(i), Wilson `U(1)`):
    if diagonal sum `<= diag_hi / 1000` (`diag_hi <= 5`) and cross-term `<= cross_hi / 1000`
    (`cross_hi <= 154`), then `(1 - diag - cross) / (1 + diag) >= 4/5`. -/
theorem torus_wilson_variance_floor_four_fifths (diag_hi cross_hi : Nat)
    (hd : diag_hi ≤ 5) (hc : cross_hi ≤ 154) :
    4 * (1000 + diag_hi) ≤ 5 * (1000 - diag_hi - cross_hi) := by
  omega

/-- Heat-Kernel `U(1)` torus all-volume variance floor clearance `>= 99/100` (Theorem 1.4(ii)):
    if diagonal sum `<= 1/1000` and cross-term `<= 1/1000`, then `(1 - 2/1000)/(1 + 1/1000) >= 99/100`. -/
theorem torus_hk_variance_floor_99 (diag_hi cross_hi : Nat)
    (hd : diag_hi ≤ 1) (hc : cross_hi ≤ 1) :
    99 * (1000 + diag_hi) ≤ 100 * (1000 - diag_hi - cross_hi) := by
  omega

/-- Heat-Kernel `U(1)` torus all-volume lower constant `> 1/1000` (Theorem 1.4(ii), retaining
    the full squared factor `(1 - kappa)^2`):
    combining variance factor `>= 99/100`, `(1 - kappa)^2 >= one_minus_k_sq_lo / 10000`
    (`one_minus_k_sq_lo >= 9604`), `8 * (1 + D_A) <= 801/100`, and `C_kap <= C_hi` (`C_hi <= 99`)
    gives `(99/100) * (one_minus_k_sq_lo / 10000) / ((801/100) * C_hi) > 1/1000`
    (cleared: `10000 * 801 * C_hi < 1000 * 99 * one_minus_k_sq_lo`). -/
theorem torus_hk_const_1000 (one_minus_k_sq_lo C_hi : Nat)
    (hk2 : 9604 ≤ one_minus_k_sq_lo) (hC : C_hi ≤ 99) :
    10000 * 801 * C_hi < 1000 * 99 * one_minus_k_sq_lo := by
  omega

end YM2DOpenBoxHarmonicLSI
