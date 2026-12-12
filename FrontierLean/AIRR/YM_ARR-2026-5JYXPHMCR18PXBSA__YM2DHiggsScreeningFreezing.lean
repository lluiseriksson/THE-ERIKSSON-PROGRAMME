/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5JYXPHMCR18PXBSA/
  Paper: Higgs Screening Versus Center-Symmetry Freezing in 2D Lattice Yang-Mills-Higgs Theory: Exact Unitary-Gauge Equivalence, Fradkin-Shenker O(1/kappa) Spectral-Gap Collapse, and Exponential Charge-q / Adjoint-Higgs Slowing Down
  Source: papers/2026/12/5J/ARR-2026-5JYXPHMCR18PXBSA/src/lean/YM2DHiggsScreeningFreezing.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# YM2DHiggsScreeningFreezing

Standalone pure-`Init` Lean 4.36.0 formalization (0 Mathlib, 0 `sorryAx`,
0 `Classical.choice`, 0 `Lean.ofReduceBool`) of the exact discrete algebraic,
graph-incidence, metric-distortion, polynomial-supersolution, Gauss-Seidel
contraction, and analytic-constant inequalities for:

*Higgs Screening Versus Center-Symmetry Freezing in 2D Lattice
Yang-Mills-Higgs Theory: Exact Unitary-Gauge Equivalence, Fradkin-Shenker
O(1/kappa) Spectral-Gap Collapse, and Exponential Charge-q / Adjoint-Higgs
Slowing Down*.
-/

namespace YM2DHiggsScreeningFreezing

private theorem int_sq_nonneg (z : Int) : 0 ≤ z * z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -z := by omega
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-! ## Section 1: Graph Incidence & Unitary-Gauge Metric Distortion (Theorem 1.1) -/

/-- Handshaking identity on the 2D open box `Lambda_L`: `2 * |E(Lambda_L)| = 4*L*(L+1)`. -/
theorem open_box_edge_handshaking (L : Nat) :
    2 * (2 * L * (L + 1)) = 4 * L * (L + 1) := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]

/-- Handshaking identity on the 2D periodic torus `T_L^2`: `4 * L^2 = 2 * |E(T_L^2)|`. -/
theorem torus_degree_handshaking (L : Nat) :
    4 * (L * L) = 2 * (2 * (L * L)) := by
  omega

/-- General graph unitary-gauge metric distortion factor `1 + 2 * Delta`:
    on 2D lattices `Lambda_L` and `T_L^2` (`Delta = 4`), `1 + 2 * 4 = 9`. -/
theorem general_graph_distortion_2d :
    1 + 2 * 4 = 9 := by
  omega

/-- Charge-`q` Abelian Higgs metric distortion denominator `(q^2 + 8) / q^2`:
    equals `9` at `q = 1` and `3` at `q = 2`. -/
theorem charge_q_distortion_exact_q1_q2 :
    (1 * 1 + 8 = 9 * (1 * 1)) ∧ (2 * 2 + 8 = 3 * (2 * 2)) := by
  refine ⟨by omega, by omega⟩

/-- For every integer charge `q >= 2`, the metric distortion `1 + 8/q^2 <= 3`. -/
theorem charge_q_distortion_bound (q : Nat) (hq : q ≥ 2) :
    q * q + 8 ≤ 3 * (q * q) := by
  have hsq : q * q ≥ 4 := Nat.mul_le_mul hq hq
  omega

/-- Adjoint `SU(2)` Higgs metric distortion factor:
    since `||ad(X)||_{g_HS^{SO(3)}}^2 = 4 * ||X||_{g_HS^{SU(2)}}^2`,
    the vertex gradient energy is bounded by `(4 * 2) / 4 = 2` times the edge
    energy, yielding the exact isometric equivalence factor `1 + 2 = 3`. -/
theorem adjoint_su2_distortion_exact :
    1 + (4 * 2) / 4 = 3 := by
  omega

/-- Cross-Hessian neighbor multiplicity on `Lambda_L` (`L >= 1`) and `T_L^2` (`L >= 2`):
    every edge lies in at most `2` plaquettes, each having `3` other edges (`2 * 3 = 6`). -/
theorem cross_hessian_row_multiplicity :
    2 * 3 = 6 := by
  omega

/-- On `T_2^2`, an edge shares `2` plaquettes with its opposite parallel edge and `1`
    plaquette with each of `4` perpendicular edges; the total cross-Hessian weight
    is still `2 + 4 * 1 = 6`. -/
theorem torus_L2_cross_hessian_sum :
    2 + 4 * 1 = 6 := by
  omega

/-! ## Section 2: Exact Polynomial Supersolution Positivity (Theorem 1.2) -/

/-- Exact cleared-denominator SOS identity for the `U(1)` supersolution
    `h(theta) = sin(theta) * exp((alpha/6)*cos(theta) + (alpha/6)*cos^2(theta))`:
    with `u = x/d in [-1, 1]` and `p = alpha*(1 - u) = P/d`,
    `9*(2+u)*(Q_U1(u) - (alpha - 5/3)) = (1+u)*((2+u)*p - 6)^2 + 12*(1-u)`. -/
theorem u1_supersolution_sos_identity (P x d : Int) :
    24 * d * d * (2 * d + x)
    + (d + x) * (2 * d + x) * (2 * d + x) * P * P
    - 12 * d * (d + x) * (2 * d + x) * P
    = (d + x) * ((2 * d + x) * P - 6 * d) * ((2 * d + x) * P - 6 * d)
      + 12 * d * d * (d - x) := by
  generalize hC : 2 * d + x = C
  have h1 : (C * P - 6 * d) * (C * P - 6 * d)
          = C * C * P * P - 12 * d * C * P + 36 * d * d := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : C * P * (C * P) = C * C * P * P := by ac_rfl
    have e2 : C * P * (6 * d) = 6 * (d * C * P) := by ac_rfl
    have e3 : 6 * d * (C * P) = 6 * (d * C * P) := by ac_rfl
    have e4 : 6 * d * (6 * d) = 36 * (d * d) := by
      have : 6 * d * (6 * d) = (6 * 6) * (d * d) := by ac_rfl
      rw [this]; omega
    have e5 : 12 * d * C * P = 12 * (d * C * P) := by ac_rfl
    have e6 : 36 * d * d = 36 * (d * d) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6]
    omega
  have hrhs : (d + x) * (C * P - 6 * d) * (C * P - 6 * d)
            = (d + x) * C * C * P * P - 12 * d * (d + x) * C * P + (d + x) * (36 * d * d) := by
    have hr : (d + x) * (C * P - 6 * d) * (C * P - 6 * d)
            = (d + x) * ((C * P - 6 * d) * (C * P - 6 * d)) := by ac_rfl
    rw [hr, h1, Int.mul_add, Int.mul_sub]
    have h3 : (d + x) * (12 * d * C * P) = 12 * d * (d + x) * C * P := by ac_rfl
    have h4 : (d + x) * (C * C * P * P) = (d + x) * C * C * P * P := by ac_rfl
    rw [h3, h4]
  have h2 : (d + x) * (36 * d * d) + 12 * d * d * (d - x) = 24 * d * d * C := by
    rw [← hC, Int.add_mul, Int.mul_sub, Int.mul_add]
    have g1 : d * (36 * d * d) = 36 * (d * d * d) := by ac_rfl
    have g2 : x * (36 * d * d) = 36 * (x * d * d) := by ac_rfl
    have g3 : 12 * d * d * d = 12 * (d * d * d) := by ac_rfl
    have g4 : 12 * d * d * x = 12 * (x * d * d) := by ac_rfl
    have g5 : 24 * d * d * (2 * d) = 48 * (d * d * d) := by
      have : 24 * d * d * (2 * d) = (24 * 2) * (d * d * d) := by ac_rfl
      rw [this]; omega
    have g6 : 24 * d * d * x = 24 * (x * d * d) := by ac_rfl
    rw [g1, g2, g3, g4, g5, g6]
    omega
  rw [hrhs]
  omega

/-- Nonnegativity of the `U(1)` supersolution RHS for all `-d <= x <= d`, `P : Int`. -/
theorem u1_supersolution_nonneg (P x d : Int) (hlo : -d ≤ x) (hhi : x ≤ d) :
    0 ≤ (d + x) * ((2 * d + x) * P - 6 * d) * ((2 * d + x) * P - 6 * d)
        + 12 * d * d * (d - x) := by
  have hdx : 0 ≤ d + x := by omega
  have hdm : 0 ≤ d - x := by omega
  have hsq : 0 ≤ ((2 * d + x) * P - 6 * d) * ((2 * d + x) * P - 6 * d) := int_sq_nonneg _
  have ht1 : 0 ≤ (d + x) * (((2 * d + x) * P - 6 * d) * ((2 * d + x) * P - 6 * d)) :=
    Int.mul_nonneg hdx hsq
  have hd2 : 0 ≤ d * d := int_sq_nonneg d
  have ht2 : 0 ≤ 12 * (d * d) * (d - x) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hd2) hdm
  have e1 : (d + x) * ((2 * d + x) * P - 6 * d) * ((2 * d + x) * P - 6 * d)
          = (d + x) * (((2 * d + x) * P - 6 * d) * ((2 * d + x) * P - 6 * d)) := by ac_rfl
  have e2 : 12 * d * d * (d - x) = 12 * (d * d) * (d - x) := by ac_rfl
  rw [e1, e2]
  omega

/-- Exact cleared-denominator SOS identity for the `SU(2)` angular (`l >= 1`) supersolution
    `h(phi) = sin^2(phi) * exp((alpha/2)*cos(phi) + (alpha/4)*cos^2(phi))`:
    `4*(1+u)*(3+u)*(Q_{l>=1}(u) - (2*alpha - 1)) = ((1+u)*(3+u)*p - (6*u+5))^2 + (23 + 4*u - 20*u^2)`. -/
theorem su2_angular_sos_identity (P x d : Int) :
    16 * d * d * (d + x) * (3 * d + x)
    + (d + x) * (3 * d + x) * (d + x) * (3 * d + x) * P * P
    - 2 * d * (d + x) * (3 * d + x) * (6 * x + 5 * d) * P
    = ((d + x) * (3 * d + x) * P - d * (6 * x + 5 * d))
      * ((d + x) * (3 * d + x) * P - d * (6 * x + 5 * d))
      + d * d * (23 * d * d + 4 * x * d - 20 * x * x) := by
  generalize hA : (d + x) * (3 * d + x) = A
  generalize hB : 6 * x + 5 * d = B
  have hsq : (A * P - d * B) * (A * P - d * B)
           = A * A * P * P - 2 * d * A * B * P + d * d * (B * B) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : A * P * (A * P) = A * A * P * P := by ac_rfl
    have e2 : A * P * (d * B) = d * A * B * P := by ac_rfl
    have e3 : d * B * (A * P) = d * A * B * P := by ac_rfl
    have e4 : d * B * (d * B) = d * d * (B * B) := by ac_rfl
    have e5 : 2 * d * A * B * P = 2 * (d * A * B * P) := by ac_rfl
    rw [e1, e2, e3, e4, e5]
    omega
  have hrem : 16 * A - B * B = 23 * d * d + 4 * x * d - 20 * x * x := by
    rw [← hA, ← hB]
    have hAexp : (d + x) * (3 * d + x) = 3 * (d * d) + 4 * (x * d) + x * x := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have g1 : d * (3 * d) = 3 * (d * d) := by ac_rfl
      have g2 : d * x = x * d := by ac_rfl
      have g3 : x * (3 * d) = 3 * (x * d) := by ac_rfl
      rw [g1, g2, g3]
      omega
    have hBexp : (6 * x + 5 * d) * (6 * x + 5 * d)
               = 36 * (x * x) + 60 * (x * d) + 25 * (d * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have g1 : 6 * x * (6 * x) = 36 * (x * x) := by
        have : 6 * x * (6 * x) = (6 * 6) * (x * x) := by ac_rfl
        rw [this]; omega
      have g2 : 6 * x * (5 * d) = 30 * (x * d) := by
        have : 6 * x * (5 * d) = (6 * 5) * (x * d) := by ac_rfl
        rw [this]; omega
      have g3 : 5 * d * (6 * x) = 30 * (x * d) := by
        have : 5 * d * (6 * x) = (5 * 6) * (x * d) := by ac_rfl
        rw [this]; omega
      have g4 : 5 * d * (5 * d) = 25 * (d * d) := by
        have : 5 * d * (5 * d) = (5 * 5) * (d * d) := by ac_rfl
        rw [this]; omega
      rw [g1, g2, g3, g4]
      omega
    have g5 : 23 * d * d = 23 * (d * d) := by ac_rfl
    have g6 : 4 * x * d = 4 * (x * d) := by ac_rfl
    have g7 : 20 * x * x = 20 * (x * x) := by ac_rfl
    rw [hAexp, hBexp, g5, g6, g7]
    omega
  have hl1 : 16 * d * d * (d + x) * (3 * d + x) = d * d * (16 * A) := by
    rw [← hA]; ac_rfl
  have hl2 : A * (d + x) * (3 * d + x) * P * P = A * A * P * P := by
    rw [← hA]; ac_rfl
  have hl3 : 2 * d * (d + x) * (3 * d + x) * B * P = 2 * d * A * B * P := by
    rw [← hA]; ac_rfl
  have hr1 : d * d * (23 * d * d + 4 * x * d - 20 * x * x) = d * d * (16 * A) - d * d * (B * B) := by
    rw [← hrem, Int.mul_sub]
  rw [hl1, hl2, hl3, hsq, hr1]
  omega

/-- Exact factorization of the `SU(2)` angular discriminant on `[-5/6, 1]`:
    `9*(23*d^2 + 4*x*d - 20*x^2) = 52*d^2 + (6*x + 5*d)*(31*d - 30*x) > 0`. -/
theorem su2_angular_discriminant_pos (x d : Int) (hd : d ≥ 1)
    (hlo : -5 * d ≤ 6 * x) (hhi : x ≤ d) :
    0 < 23 * d * d + 4 * x * d - 20 * x * x := by
  have hfac : 9 * (23 * d * d + 4 * x * d - 20 * x * x)
            = 52 * d * d + (6 * x + 5 * d) * (31 * d - 30 * x) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have g1 : 6 * x * (31 * d) = 186 * (x * d) := by
      have : 6 * x * (31 * d) = (6 * 31) * (x * d) := by ac_rfl
      rw [this]; omega
    have g2 : 6 * x * (30 * x) = 180 * (x * x) := by
      have : 6 * x * (30 * x) = (6 * 30) * (x * x) := by ac_rfl
      rw [this]; omega
    have g3 : 5 * d * (31 * d) = 155 * (d * d) := by
      have : 5 * d * (31 * d) = (5 * 31) * (d * d) := by ac_rfl
      rw [this]; omega
    have g4 : 5 * d * (30 * x) = 150 * (x * d) := by
      have : 5 * d * (30 * x) = (5 * 30) * (x * d) := by ac_rfl
      rw [this]; omega
    have g5 : 23 * d * d = 23 * (d * d) := by ac_rfl
    have g6 : 4 * x * d = 4 * (x * d) := by ac_rfl
    have g7 : 20 * x * x = 20 * (x * x) := by ac_rfl
    have g8 : 52 * d * d = 52 * (d * d) := by ac_rfl
    rw [g1, g2, g3, g4, g5, g6, g7, g8]
    omega
  have hp1 : 0 ≤ 6 * x + 5 * d := by omega
  have hp2 : 0 ≤ 31 * d - 30 * x := by omega
  have hp12 : 0 ≤ (6 * x + 5 * d) * (31 * d - 30 * x) := Int.mul_nonneg hp1 hp2
  have hd2 : 1 ≤ d * d := by
    have := Int.mul_le_mul hd hd (by omega) (by omega)
    omega
  have g8 : 52 * d * d = 52 * (d * d) := by ac_rfl
  rw [g8] at hfac
  omega

/-- Exact cleared-denominator SOS identity for the `SU(2)` radial (`l = 0`, differentiated)
    supersolution `h(phi) = sin^2(phi) * exp((alpha/5)*cos(phi) + (2*alpha/5)*cos^2(phi))`:
    `25*(3+2*u)*(Q_{l=0}(u) - (4*alpha - 21/5)) = 2*(1+u)*(2*(3+2*u)*p - 15)^2 + 90*(1-u)`. -/
theorem su2_radial_sos_identity (P x d : Int) :
    180 * d * d * (3 * d + 2 * x)
    + 8 * (d + x) * (3 * d + 2 * x) * (3 * d + 2 * x) * P * P
    - 120 * d * (d + x) * (3 * d + 2 * x) * P
    = 2 * (d + x) * (2 * (3 * d + 2 * x) * P - 15 * d)
                  * (2 * (3 * d + 2 * x) * P - 15 * d)
      + 90 * d * d * (d - x) := by
  generalize hC : 3 * d + 2 * x = C
  have hsq : (2 * C * P - 15 * d) * (2 * C * P - 15 * d)
           = 4 * C * C * P * P - 60 * d * C * P + 225 * d * d := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : 2 * C * P * (2 * C * P) = 4 * (C * C * P * P) := by
      have : 2 * C * P * (2 * C * P) = (2 * 2) * (C * C * P * P) := by ac_rfl
      rw [this]; omega
    have e2 : 2 * C * P * (15 * d) = 30 * (d * C * P) := by
      have : 2 * C * P * (15 * d) = (2 * 15) * (d * C * P) := by ac_rfl
      rw [this]; omega
    have e3 : 15 * d * (2 * C * P) = 30 * (d * C * P) := by
      have : 15 * d * (2 * C * P) = (15 * 2) * (d * C * P) := by ac_rfl
      rw [this]; omega
    have e4 : 15 * d * (15 * d) = 225 * (d * d) := by
      have : 15 * d * (15 * d) = (15 * 15) * (d * d) := by ac_rfl
      rw [this]; omega
    have e5 : 4 * C * C * P * P = 4 * (C * C * P * P) := by ac_rfl
    have e6 : 60 * d * C * P = 60 * (d * C * P) := by ac_rfl
    have e7 : 225 * d * d = 225 * (d * d) := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7]
    omega
  have hrhs : 2 * (d + x) * (2 * C * P - 15 * d) * (2 * C * P - 15 * d)
            = 8 * (d + x) * C * C * P * P - 120 * d * (d + x) * C * P + 2 * (d + x) * (225 * d * d) := by
    have hr : 2 * (d + x) * (2 * C * P - 15 * d) * (2 * C * P - 15 * d)
            = 2 * (d + x) * ((2 * C * P - 15 * d) * (2 * C * P - 15 * d)) := by ac_rfl
    rw [hr, hsq, Int.mul_add, Int.mul_sub]
    have ha1 : 2 * (d + x) * (4 * C * C * P * P) = 8 * (d + x) * C * C * P * P := by
      have s1 : 2 * (d + x) * (4 * C * C * P * P) = (2 * 4) * ((d + x) * C * C * P * P) := by ac_rfl
      have s2 : 8 * (d + x) * C * C * P * P = 8 * ((d + x) * C * C * P * P) := by ac_rfl
      rw [s1, s2]; omega
    have ha2 : 2 * (d + x) * (60 * d * C * P) = 120 * d * (d + x) * C * P := by
      have s1 : 2 * (d + x) * (60 * d * C * P) = (2 * 60) * (d * (d + x) * C * P) := by ac_rfl
      have s2 : 120 * d * (d + x) * C * P = 120 * (d * (d + x) * C * P) := by ac_rfl
      rw [s1, s2]; omega
    rw [ha1, ha2]
  have hrem : 2 * (d + x) * (225 * d * d) + 90 * d * d * (d - x) = 180 * d * d * C := by
    rw [← hC, Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_add]
    have g1 : 2 * d * (225 * d * d) = 450 * (d * d * d) := by
      have : 2 * d * (225 * d * d) = (2 * 225) * (d * d * d) := by ac_rfl
      rw [this]; omega
    have g2 : 2 * x * (225 * d * d) = 450 * (x * d * d) := by
      have : 2 * x * (225 * d * d) = (2 * 225) * (x * d * d) := by ac_rfl
      rw [this]; omega
    have g3 : 90 * d * d * d = 90 * (d * d * d) := by ac_rfl
    have g4 : 90 * d * d * x = 90 * (x * d * d) := by ac_rfl
    have g5 : 180 * d * d * (3 * d) = 540 * (d * d * d) := by
      have : 180 * d * d * (3 * d) = (180 * 3) * (d * d * d) := by ac_rfl
      rw [this]; omega
    have g6 : 180 * d * d * (2 * x) = 360 * (x * d * d) := by
      have : 180 * d * d * (2 * x) = (180 * 2) * (x * d * d) := by ac_rfl
      rw [this]; omega
    rw [g1, g2, g3, g4, g5, g6]
    omega
  rw [hrhs]
  omega

/-- Nonnegativity of the `SU(2)` radial (`l = 0`) supersolution RHS for all `-d <= x <= d`, `P : Int`. -/
theorem su2_radial_supersolution_nonneg (P x d : Int) (hlo : -d ≤ x) (hhi : x ≤ d) :
    0 ≤ 2 * (d + x) * (2 * (3 * d + 2 * x) * P - 15 * d)
                    * (2 * (3 * d + 2 * x) * P - 15 * d)
        + 90 * d * d * (d - x) := by
  have hdx : 0 ≤ d + x := by omega
  have hdm : 0 ≤ d - x := by omega
  have hsq : 0 ≤ (2 * (3 * d + 2 * x) * P - 15 * d) * (2 * (3 * d + 2 * x) * P - 15 * d) :=
    int_sq_nonneg _
  have ht1 : 0 ≤ 2 * (d + x) * ((2 * (3 * d + 2 * x) * P - 15 * d) * (2 * (3 * d + 2 * x) * P - 15 * d)) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hdx) hsq
  have hd2 : 0 ≤ d * d := int_sq_nonneg d
  have ht2 : 0 ≤ 90 * (d * d) * (d - x) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hd2) hdm
  have e1 : 2 * (d + x) * (2 * (3 * d + 2 * x) * P - 15 * d) * (2 * (3 * d + 2 * x) * P - 15 * d)
          = 2 * (d + x) * ((2 * (3 * d + 2 * x) * P - 15 * d) * (2 * (3 * d + 2 * x) * P - 15 * d)) := by ac_rfl
  have e2 : 90 * d * d * (d - x) = 90 * (d * d) * (d - x) := by ac_rfl
  rw [e1, e2]
  omega

/-- Unification of `SU(2)` radial (`2*alpha - 21/10`) and angular (`alpha - 1/2`) spectral gaps:
    for every `alpha = a / 10 >= 16/10` (`a >= 16`), `2*alpha - 21/10 >= alpha - 1/2`. -/
theorem su2_radial_beats_angular (a : Nat) (ha : a ≥ 16) :
    2 * a - 21 ≥ a - 5 := by
  omega

/-! ## Section 3: Fradkin-Shenker Higgs-Cone Contraction & Gauss-Seidel Bounds (Theorem 1.2) -/

/-- For `U(1)` fundamental Higgs with `kappa > 8*|beta| + 5/3` (cleared by 3: `3*k > 24*b + 5`),
    the single-site gap `rho = kappa - 2*|beta| - 5/3` strictly dominates the cross-Hessian
    row sum `6*|beta|` (`rho - 6*|beta| = kappa - 8*|beta| - 5/3 > 0`). -/
theorem fradkin_shenker_u1_cone_contraction (k b : Nat) (hcone : 3 * k > 24 * b + 5) :
    (3 * k - 6 * b - 5) > 18 * b := by
  omega

/-- In the explicit half-contraction `U(1)` Higgs cone `kappa >= 14*|beta| + 5/3`
    (cleared by 3: `3*k >= 42*b + 5`), `theta = 6*|beta|/rho <= 1/2`, so
    `rho*(1 - theta)^2 >= rho/4`. -/
theorem fradkin_shenker_u1_half_contraction (k b : Nat) (hcone : 3 * k ≥ 42 * b + 5) :
    2 * (18 * b) ≤ 3 * k - 6 * b - 5 := by
  omega

/-- For `SU(2)` fundamental Higgs with `kappa > 8*|beta| + 2` (cleared by 2: `2*k > 16*b + 4`),
    both `alpha_e >= kappa - 2*|beta| >= 2` and `rho = kappa - 2*|beta| - 1/2 > 6*|beta|`. -/
theorem fradkin_shenker_su2_cone_contraction (k b : Nat) (hcone : 2 * k > 16 * b + 4) :
    (k ≥ 2 * b + 2) ∧ (2 * k - 4 * b - 1 > 12 * b) := by
  refine ⟨by omega, by omega⟩

/-- In the explicit half-contraction `SU(2)` Higgs cone `kappa >= 14*|beta| + 2`,
    `theta = 6*|beta|/rho <= 1/2` (and `alpha_e >= 2`). -/
theorem fradkin_shenker_su2_half_contraction (k b : Nat) (hcone : 2 * k ≥ 28 * b + 4) :
    (k ≥ 2 * b + 2) ∧ (2 * (12 * b) ≤ 2 * k - 4 * b - 1) := by
  refine ⟨by omega, by omega⟩

/-- Gauss-Seidel contraction identity for `0 <= theta <= 1`:
    if `Ru <= theta * u` with `R = L + U` (`L, U >= 0`), then
    `U u <= theta * (u - L u)` because `(1 - theta) * L u >= 0`.
    Integer-scaled verification with `theta = p / q <= 1`. -/
theorem gauss_seidel_stein_rosenberg_step (p q lu uu u : Nat)
    (hpq : p ≤ q) (hR : q * (lu + uu) ≤ p * u) (hL : lu ≤ u) :
    q * uu ≤ p * (u - lu) := by
  have h1 : p * lu ≤ q * lu := Nat.mul_le_mul_right lu hpq
  have h2 : p * (u - lu) + p * lu = p * u := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]
  have h3 : q * (lu + uu) = q * lu + q * uu := Nat.mul_add q lu uu
  omega

/-- Nonnegativity of `a_n >= 0` implies `sum a_n^2 <= (sum a_n)^2` (two-term step
    supporting finite partial sum `||W_N||_2^2 >= sum_{n=0}^N ||w^(n)||_2^2`). -/
theorem sum_sq_le_sq_sum (a b : Nat) :
    a * a + b * b ≤ (a + b) * (a + b) := by
  have h : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hc : b * a = a * b := Nat.mul_comm b a
    omega
  omega

/-- Strong-coupling `U(1)` LSI strip (`|beta| < 1 / (6 * C_LS_max)`):
    for `alpha <= 2`, Holley-Stroock gives `C_LS(w_alpha^{U(1)}) <= e^4 < 55` (`272^4 < 55*100^4`);
    for `alpha >= 2`, our self-contained bound gives Barthe-Roberto constant
    `D_BR(alpha) <= 2*pi^2 < 20` (`2 * 315^2 = 198450 < 200000 = 20 * 100^2`). -/
theorem strong_coupling_lsi_strip_threshold :
    (272 * 272 * 272 * 272 < 55 * 100 * 100 * 100 * 100) ∧ (2 * 315 * 315 < 20 * 100 * 100) := by
  refine ⟨by omega, by omega⟩

/-! ## Section 4: Charge-q Abelian Higgs & Adjoint SU(2) Freezing Constants (Theorems 1.3 & 1.4) -/

/-- Exact single-plaquette denominator for charge-`q` Abelian Higgs (`q >= 2`):
    `4 * (1 + 8/q^2) = 4*(q^2 + 8)/q^2 <= 12`, with exact equality `12` at `q = 2`. -/
theorem charge_q_plaquette_denom_exact (q : Nat) (hq : q ≥ 2) :
    4 * (q * q + 8) ≤ 12 * (q * q) := by
  have hsq : q * q ≥ 4 := Nat.mul_le_mul hq hq
  omega

/-- Positive exponential growth rate in the charge-`q` (`q >= 2`) all-volume single-plaquette
    lower bound inside the Fradkin-Shenker Higgs cone `kappa >= 8*|beta| + 2`:
    on `Lambda_L` (`m = 1`), `2*kappa - 4*|beta| >= (3/2)*kappa` (cleared: `4*k - 8*b >= 3*k`);
    on `T_L^2` (`m = 2`), `2*kappa - 6*|beta| >= (5/4)*kappa` (cleared: `8*k - 24*b >= 5*k`). -/
theorem charge_q_exponential_exponent_in_cone (k b : Nat) (hcone : k ≥ 8 * b) :
    (4 * k - 8 * b ≥ 3 * k) ∧ (8 * k - 24 * b ≥ 5 * k) := by
  refine ⟨by omega, by omega⟩

/-- Adjoint `SU(2)` partition function lower bound constant:
    `Z_ad(kappa) >= (1/21) * kappa^(-3/2) * e^(4*kappa)` for `kappa >= 2`,
    using `I_ad = int_0^8 e^(-2u) sqrt(u) du > 313/1000` and `2*pi < 629/100`:
    `21 * 3130 = 65730 > 62900 = 100 * 629`. -/
theorem adjoint_su2_Z_const_21 :
    21 * 3130 > 100 * 629 := by
  omega

/-- Adjoint `SU(2)` single-edge gradient bound constant:
    `N_ad(kappa) <= (3/2) * sqrt(kappa)` using `8 / (pi^(3/2) * erf(2*sqrt(2))^2) < 3/2`,
    and `(3/2) / (1/21) = 63/2 < 32`. -/
theorem adjoint_su2_grad_const_32 :
    (3 * 21 = 63) ∧ (63 < 2 * 32) := by
  refine ⟨by omega, by omega⟩

/-- Adjoint `SU(2)` `T_L^2` Polyakov-loop constant:
    metric distortion `3`, variance floor `1/2`, gradient cap `32*L`:
    `3 * 2 * 32 = 192`. -/
theorem adjoint_su2_polyakov_const_192 :
    3 * 2 * 32 = 192 := by
  omega

/-- Adjoint `SU(2)` volume-uniform single-plaquette constant:
    metric distortion `3`, variance floor `1/(2*cosh^2(2m|beta|))`, `4` edges * `32`:
    `3 * 2 * 4 * 32 = 768`. -/
theorem adjoint_su2_plaquette_const_768 :
    3 * 2 * 4 * 32 = 768 := by
  omega

/-- Positive exponential growth rate in the adjoint `SU(2)` all-volume single-plaquette
    lower bound inside the Fradkin-Shenker Higgs cone `kappa >= 8*|beta| + 6`:
    on `Lambda_L` (`m = 1`), `4*kappa - 8*|beta| >= 3*kappa`;
    on `T_L^2` (`m = 2`), `4*kappa - 12*|beta| >= (5/2)*kappa` (cleared: `8*k - 24*b >= 5*k`). -/
theorem adjoint_su2_exponential_exponent_in_cone (k b : Nat) (hcone : k ≥ 8 * b) :
    (4 * k - 8 * b ≥ 3 * k) ∧ (8 * k - 24 * b ≥ 5 * k) := by
  refine ⟨by omega, by omega⟩

/-- Adjoint `SU(2)` tail probability constant:
    `(2/pi) / (1/21) = 42/pi < 14` (`42 * 100 = 4200 < 4396 = 14 * 314`),
    and for `4` edges of a single plaquette, `4 * 14 = 56`. -/
theorem adjoint_su2_tail_const_14_56 :
    (42 * 100 < 14 * 314) ∧ (4 * 14 = 56) := by
  refine ⟨by omega, by omega⟩

end YM2DHiggsScreeningFreezing
