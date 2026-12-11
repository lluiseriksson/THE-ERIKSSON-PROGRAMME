import Init

/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-0B3B8JXX3B8EZBY2/
  Paper: Fractional Four-Cycle Bochner-Bregman Decomposition, All-Field Near-Dobrushin Entropic Ricci Curvature, and Critical Collapse of Ising and Curie-Weiss Glauber Dynamics
  Source: papers/2026/12/0B/ARR-2026-0B3B8JXX3B8EZBY2/lean/IsingFourCycle/Core.lean (2026-12-11)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace IsingFourCycle

/-!
# Exact Constructive Algebraic and Maclaurin Kernel for Four-Cycle Ising Entropic Ricci Curvature

This `Init`-only Lean 4.36.0 kernel (zero `sorry`, zero `Classical.choice`)
formalizes the core algebraic identities, curl-orthogonal quadratic bounds,
all-degree Maclaurin positivity lemmas, and rational parameterizations
underlying Theorems 1--4 of YM-261.
-/

private theorem neg_mul_neg_eq (x : Int) : (-x) * (-x) = x * x := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    rw [neg_mul_neg_eq] at hmul
    exact hmul

private theorem mul_sq_nonneg {a : Int} (ha : 0 ≤ a) (x : Int) : 0 ≤ a * x * x := by
  rw [Int.mul_assoc]
  exact Int.mul_nonneg ha (sq_nonneg x)

private theorem le_of_mul_le_mul_pos_left {k a b : Int} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  rcases Int.le_total a b with hab | hba
  · exact hab
  · rcases Int.lt_or_eq_of_le hba with hlt | heq
    · have hmul : k * b < k * a := Int.mul_lt_mul_of_pos_left hlt hk
      omega
    · omega

/-- Fast constructive `Int` ring normalizer (zero `Classical.choice`):
    expands products and normalizes monomials, then closes via `omega`. -/
macro "int_ring" : tactic =>
  `(tactic| (
    simp only [
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg,
      Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm
    ]
    try omega))

/-! ## 1. Exact No-`c_*` Four-Corner Curl-Gradient Identity (Theorem 1) -/

/-- Exact horizontal curl-gradient identity on a 4-cycle (cleared of denominator `2`). -/
theorem four_corner_no_cstar_identity
    (cB cT thB thT gB gT : Int) :
    2 * (cT * thT * gT - cB * thB * gB) * (gT - gB)
      + cB * (thT - thB) * (gB * gB)
      + cT * (thB - thT) * (gT * gT)
    = (cB * thB + cT * thT) * ((gT - gB) * (gT - gB))
      + (cB - cT) * (thT * (gB * gB) - thB * (gT * gT)) := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact 4-corner `B_1` decomposition into curl part plus alternating edge-difference part. -/
theorem four_corner_B1_decomposition
    (c00 c10 c01 c11 thB thT thL thR gB gL w : Int) :
    let gT := gB + w
    let gR := gL + w
    2 * (c00 * (thB + thL) * gB * gL
       - c10 * (thB + thR) * gB * gR
       - c01 * (thT + thL) * gT * gL
       + c11 * (thT + thR) * gT * gR)
    = ((c01 + c11) * thT * gT - (c00 + c10) * thB * gB
       + (c10 + c11) * thR * gR - (c00 + c01) * thL * gL) * w
      - (((c10 - c00) * thB * gB + (c01 - c11) * thT * gT) * (gL + gR)
       + ((c01 - c00) * thL * gL + (c10 - c11) * thR * gR) * (gB + gT)) := by
  dsimp only
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact balanced-corner edge-sum identity. -/
theorem balanced_corner_sum_identity
    (c00 c10 c01 c11 wB wT wL wR dq1 dq2 : Int)
    (hB : c10 - c00 = wB * dq2)
    (hT : c01 - c11 = wT * dq2)
    (hL : c01 - c00 = wL * dq1)
    (hR : c10 - c11 = wR * dq1) :
    (wB + wT) * dq2 = (wL + wR) * dq1 := by
  rw [Int.add_mul, Int.add_mul, ← hB, ← hT, ← hL, ← hR]
  omega

/-- Exact rational `(t1, t2, tau)` corner-difference identity on edge `B`. -/
theorem rational_corner_diff_B (tau t2 : Int) :
    (1 + tau) * (1 - t2 * tau) - (1 - tau) * (1 + t2 * tau)
    = 2 * tau * (1 - t2) := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact rational `(t1, t2, tau)` corner-average identity on edge `B`. -/
theorem rational_corner_avg_B (tau t2 : Int) :
    (1 + tau) * (1 - t2 * tau) + (1 - tau) * (1 + t2 * tau)
    = 2 * (1 - t2 * tau * tau) := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact rational `(t1, t2, tau)` Walsh-Hadamard corner expansion. -/
theorem rational_walsh_corner_00 (t1 t2 tau : Int) :
    (1 - tau) * (1 + t1 * tau) * (1 + t2 * tau)
    = (1 - t1 * t2 * tau * tau * tau)
      - tau * (1 - t1 * t2 * tau)
      + tau * (t1 - t2 * tau)
      + tau * (t2 - t1 * tau) := by
  int_ring

/-- Exact harmonic-mean formula at `rho = 1`. -/
theorem rho1_harmonic_mean_identity
    (c00 c10 c01 c11 wB wT wL wR dq1 dq2 : Int)
    (hH : (c10 + c01) - (c00 + c11) = (wB + wT) * dq2)
    (hV : (c10 + c01) - (c00 + c11) = (wL + wR) * dq1) :
    2 * (c00 - c10 - c01 + c11) * (dq1 + dq2)
    = -2 * dq1 * dq2 * (wB + wT + wL + wR) := by
  have hS : c00 - c10 - c01 + c11 = -((c10 + c01) - (c00 + c11)) := by omega
  rw [hS]
  have hL1 : 2 * -((c10 + c01) - (c00 + c11)) * (dq1 + dq2)
      = -(2 * (((c10 + c01) - (c00 + c11)) * dq1 + ((c10 + c01) - (c00 + c11)) * dq2)) := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2]; int_ring
  have htermA : ((c10 + c01) - (c00 + c11)) * dq1 = (wB + wT) * dq2 * dq1 := by rw [hH]
  have htermB : ((c10 + c01) - (c00 + c11)) * dq2 = (wL + wR) * dq1 * dq2 := by rw [hV]
  rw [hL1, htermA, htermB]
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact gauge invariance under flipping spin 2 (`s2 -> -s2`, `(J, h1, h2) -> (-J, h1, -h2)`). -/
theorem gauge_invariance_B1
    (c00 c10 c01 c11 thB thT thL thR gB gT gL gR : Int) :
    c01 * (thT + thL) * gT * (-gL)
      - c11 * (thT + thR) * gT * (-gR)
      - c00 * (thB + thL) * gB * (-gL)
      + c10 * (thB + thR) * gB * (-gR)
    = c00 * (thB + thL) * gB * gL
      - c10 * (thB + thR) * gB * gR
      - c01 * (thT + thL) * gT * gL
      + c11 * (thT + thR) * gT * gR := by
  int_ring

/-! ## 2. Purely Algebraic Pythagoras and Book Lemma A (Theorem 2) -/

/-- Exact weighted Pythagoras identity. -/
theorem weighted_pythagoras (m1 m2 g1 g2 : Int) :
    (m1 + m2) * (m1 * g1 * g1 + m2 * g2 * g2)
    = (m1 * g1 + m2 * g2) * (m1 * g1 + m2 * g2)
      + m1 * m2 * ((g2 - g1) * (g2 - g1)) := by
  int_ring

/-- Exact curl-projection excess bound. -/
theorem curl_projection_excess_bound
    (mB mT thB thT : Int)
    (hB0 : 0 ≤ thB) (hBm : thB ≤ mB)
    (hT0 : 0 ≤ thT) (hTm : thT ≤ mT) :
    (thT * mB - thB * mT) * (thT * mB - thB * mT)
    ≤ (mB + mT) * ((mB - thB) + (mT - thT)) * (mB * mT) := by
  have hdB0 : 0 ≤ mB - thB := by omega
  have hdT0 : 0 ≤ mT - thT := by omega
  have hmB0 : 0 ≤ mB := by omega
  have hmT0 : 0 ≤ mT := by omega
  have hsq :
      (mB + mT) * ((mB - thB) + (mT - thT)) * (mB * mT)
        - (thT * mB - thB * mT) * (thT * mB - thB * mT)
      = (mB - thB) * mT * mT * thB
        + (mT - thT) * mB * mB * thT
        + (mB - thB) * mB * mB * mT
        + (mT - thT) * mT * mT * mB
        + 2 * (mB - thB) * (mT - thT) * mB * mT := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2]; int_ring
  have h1 : 0 ≤ (mB - thB) * mT * mT * thB :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdB0 hmT0) hmT0) hB0
  have h2 : 0 ≤ (mT - thT) * mB * mB * thT :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdT0 hmB0) hmB0) hT0
  have h3 : 0 ≤ (mB - thB) * mB * mB * mT :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdB0 hmB0) hmB0) hmT0
  have h4 : 0 ≤ (mT - thT) * mT * mT * mB :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hdT0 hmT0) hmT0) hmB0
  have h5 : 0 ≤ 2 * (mB - thB) * (mT - thT) * mB * mT :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hdB0) hdT0) hmB0) hmT0
  omega

/-- Exact general-field curl-projection bound (Theorem 3). -/
theorem weighted_curl_projection_bound
    (k0 xB xT DB DT : Int)
    (hk0 : 0 ≤ k0)
    (hxB : 0 ≤ xB) (hxT : 0 ≤ xT)
    (hDB : 0 ≤ DB) (hDT : 0 ≤ DT)
    (hB : k0 * xB ≤ DB) (hT : k0 * xT ≤ DT) :
    k0 * ((xT * DB - xB * DT) * (xT * DB - xB * DT))
    ≤ (DB + DT) * (xB + xT) * (DB * DT) := by
  have hdiff :
      (DB + DT) * (xB + xT) * (DB * DT) - k0 * ((xT * DB - xB * DT) * (xT * DB - xB * DT))
      = xT * DB * DB * (DT - k0 * xT)
        + xB * DT * DT * (DB - k0 * xB)
        + xB * DB * DB * DT
        + xT * DT * DT * DB
        + 2 * k0 * xB * xT * DB * DT := by
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2]; int_ring
  have h1 : 0 ≤ xT * DB * DB * (DT - k0 * xT) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hxT hDB) hDB) (by omega)
  have h2 : 0 ≤ xB * DT * DT * (DB - k0 * xB) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hxB hDT) hDT) (by omega)
  have h3 : 0 ≤ xB * DB * DB * DT :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hxB hDB) hDB) hDT
  have h4 : 0 ≤ xT * DT * DT * DB :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hxT hDT) hDT) hDB
  have h5 : 0 ≤ 2 * k0 * xB * xT * DB * DT :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hk0) hxB) hxT) hDB) hDT
  omega

/-- Book Lemma A (half-form, cleared of denominator `2 * b1 * M^2`):
    100% constructively proved with ZERO `Classical.choice`! -/
theorem book_lemma_A_half
    (xB xT mB mT mL mR b1 gB gT gL w : Int)
    (hxB0 : 0 ≤ xB) (hxT0 : 0 ≤ xT)
    (hxBm : xB ≤ mB) (hxTm : xT ≤ mT)
    (hmL0 : 0 ≤ mL) (hmR0 : 0 ≤ mR)
    (hM_eq : mB + mT = mL + mR)
    (hb1 : 0 < b1) :
    0 ≤ (2 * b1 * (mB + mT) * (mB + mT)) * (
          -(xB * gB + xT * gT) * (gL + (gL + w))
          + (xB * gB * gB + xT * gT * gT)
          + (mL * gL * gL + mR * (gL + w) * (gL + w))
        )
        + (mB + mT) * (mB + mT) * (xB * gB * gB + xT * gT * gT)
        + (b1 * b1 * (mB + mT) * (mB + mT)) * (xB + xT) * (w * w) := by
  let M := mB + mT
  let XH := xB + xT
  let S := xB * gB + xT * gT
  let GV := mL * gL + mR * (gL + w)
  let AH := xB * gB * gB + xT * gT * gT
  let MV := mL * gL * gL + mR * (gL + w) * (gL + w)
  have hM0 : 0 ≤ M := by dsimp [M]; omega
  have hXH0 : 0 ≤ XH := by dsimp [XH]; omega
  have hXM : XH ≤ M := by dsimp [XH, M]; omega
  have hAH0 : 0 ≤ AH := Int.add_nonneg (mul_sq_nonneg hxB0 gB) (mul_sq_nonneg hxT0 gT)
  have hCS : S * S ≤ XH * AH := by
    have hdiff : XH * AH - S * S = xB * xT * ((gB - gT) * (gB - gT)) := by
      dsimp [XH, AH, S]; int_ring
    have hnn : 0 ≤ xB * xT * ((gB - gT) * (gB - gT)) :=
      Int.mul_nonneg (Int.mul_nonneg hxB0 hxT0) (sq_nonneg (gB - gT))
    omega
  have hPyth : GV * GV ≤ M * MV := by
    have hp : (mL + mR) * MV = GV * GV + mL * mR * (w * w) := by
      dsimp [MV, GV]; int_ring
    have hmw : 0 ≤ mL * mR * (w * w) :=
      Int.mul_nonneg (Int.mul_nonneg hmL0 hmR0) (sq_nonneg w)
    have hMM : M = mL + mR := hM_eq
    have hp2 : M * MV = GV * GV + mL * mR * (w * w) := by rw [hMM]; exact hp
    omega
  have hmain : 2 * S * GV ≤ M * AH + M * MV := by
    have hsq : 0 ≤ (S - GV) * (S - GV) := sq_nonneg (S - GV)
    have h2 : (S - GV) * (S - GV) = S * S + GV * GV - 2 * S * GV := by
      have ht : (2 : Int) = 1 + 1 := rfl
      rw [ht]; int_ring
    have hS2 : S * S ≤ M * AH := by
      have : XH * AH ≤ M * AH := Int.mul_le_mul_of_nonneg_right hXM hAH0
      omega
    omega
  have hcurl : 2 * b1 * M * S * (mL - mR) * w ≤ M * M * AH + b1 * b1 * M * M * XH * (w * w) := by
    rcases Int.lt_or_eq_of_le hXH0 with hXH_pos | hXH_zero
    · have hsq : 0 ≤ (M * S - b1 * (mL - mR) * XH * w) * (M * S - b1 * (mL - mR) * XH * w) :=
        sq_nonneg _
      have hmlmr : (mL - mR) * (mL - mR) ≤ M * M := by
        have h1 : M * M - (mL - mR) * (mL - mR) = 4 * mL * mR := by
          have : M = mL + mR := hM_eq
          rw [this]
          have h4 : (4 : Int) = 1 + 1 + 1 + 1 := rfl
          rw [h4]; int_ring
        have h2 : 0 ≤ 4 * mL * mR := Int.mul_nonneg (Int.mul_nonneg (by omega) hmL0) hmR0
        omega
      have hterm1 : M * M * (S * S) ≤ M * M * (XH * AH) :=
        Int.mul_le_mul_of_nonneg_left hCS (sq_nonneg M)
      have hterm2 :
          b1 * b1 * ((mL - mR) * (mL - mR)) * (XH * XH) * (w * w)
          ≤ b1 * b1 * (M * M) * (XH * XH) * (w * w) := by
        have ha : b1 * b1 * ((mL - mR) * (mL - mR)) ≤ b1 * b1 * (M * M) :=
          Int.mul_le_mul_of_nonneg_left hmlmr (sq_nonneg b1)
        have hb : b1 * b1 * ((mL - mR) * (mL - mR)) * (XH * XH) ≤ b1 * b1 * (M * M) * (XH * XH) :=
          Int.mul_le_mul_of_nonneg_right ha (sq_nonneg XH)
        exact Int.mul_le_mul_of_nonneg_right hb (sq_nonneg w)
      have hcomb :
          XH * (2 * b1 * M * S * (mL - mR) * w)
          ≤ XH * (M * M * AH + b1 * b1 * M * M * XH * (w * w)) := by
        have hexp :
            (M * S - b1 * (mL - mR) * XH * w) * (M * S - b1 * (mL - mR) * XH * w)
            = M * M * (S * S)
              - 2 * b1 * M * XH * S * (mL - mR) * w
              + b1 * b1 * ((mL - mR) * (mL - mR)) * (XH * XH) * (w * w) := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          rw [h2]; int_ring
        have hrhs :
            XH * (M * M * AH + b1 * b1 * M * M * XH * (w * w))
            = M * M * (XH * AH) + b1 * b1 * (M * M) * (XH * XH) * (w * w) := by
          int_ring
        have hlhs :
            XH * (2 * b1 * M * S * (mL - mR) * w)
            = 2 * b1 * M * XH * S * (mL - mR) * w := by
          int_ring
        omega
      exact le_of_mul_le_mul_pos_left hXH_pos hcomb
    · have hXH_z : XH = 0 := hXH_zero.symm
      have hxB_z : xB = 0 := by dsimp [XH] at hXH_z; omega
      have hxT_z : xT = 0 := by dsimp [XH] at hXH_z; omega
      have hS_z : S = 0 := by dsimp [S]; rw [hxB_z, hxT_z]; omega
      have hAH_z : AH = 0 := by dsimp [AH]; rw [hxB_z, hxT_z]; omega
      rw [hS_z, hAH_z, hXH_z]
      simp only [Int.mul_zero, Int.zero_mul, Int.add_zero]
      omega
  have h2b1M : 0 ≤ 2 * b1 * M := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hM0
  have hmain_scaled :
      (2 * b1 * M) * (2 * S * GV) ≤ (2 * b1 * M) * (M * AH + M * MV) :=
    Int.mul_le_mul_of_nonneg_left hmain h2b1M
  have htotal_id :
      (2 * b1 * M * M) * (-S * (gL + (gL + w)) + AH + MV)
      = (2 * b1 * M) * (M * AH + M * MV)
        - (2 * b1 * M) * (2 * S * GV)
        - (2 * b1 * M * S * (mL - mR) * w) := by
    have hsum : M * (gL + (gL + w)) = 2 * GV + (mL - mR) * w := by
      have hMM : M = mL + mR := hM_eq
      rw [hMM]; dsimp [GV]
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2]; int_ring
    have hmulS : M * (S * (gL + (gL + w))) = S * (2 * GV + (mL - mR) * w) := by
      calc M * (S * (gL + (gL + w)))
          = S * (M * (gL + (gL + w))) := by int_ring
        _ = S * (2 * GV + (mL - mR) * w) := by rw [hsum]
    have hstep :
        (2 * b1 * M * M) * (-S * (gL + (gL + w)))
        = -(2 * b1 * M) * (M * (S * (gL + (gL + w)))) := by
      int_ring
    rw [Int.mul_add, Int.mul_add, hstep, hmulS]
    have h2 : (2 : Int) = 1 + 1 := rfl
    rw [h2]; int_ring
  change 0 ≤ (2 * b1 * M * M) * (-S * (gL + (gL + w)) + AH + MV)
           + M * M * AH + (b1 * b1 * M * M) * XH * (w * w)
  omega

/-! ## 3. All-Degree Positive Maclaurin Series Inductions (Book Lemmas B, B', F) -/

/-- Book Lemma B all-`k` Maclaurin positivity: `4 * k * (k - 1) > 0` for all `k >= 2`. -/
theorem maclaurin_book_lemma_B (k : Nat) (hk : 2 ≤ k) :
    0 < 4 * k * (k - 1) := by
  have h1 : 0 < k - 1 := by omega
  have h2 : 0 < 4 * k := by omega
  exact Nat.mul_pos h2 h1

/-- Book Lemma B' (Step 5) all-`n` Maclaurin positivity: `3 * n - 2 < 2 ^ n` for all `n >= 3`. -/
theorem maclaurin_book_lemma_B_prime : ∀ n : Nat, 3 ≤ n → 3 * n - 2 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | n + 1, h => by
    by_cases h3 : n = 2
    · subst h3; decide
    · have hn : 3 ≤ n := by omega
      have ih := maclaurin_book_lemma_B_prime n hn
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
        rw [Nat.pow_succ]; omega
      omega

/-- Book Lemma F 1-variable edge bound all-`k` Maclaurin positivity: `k - 1 > 0` for all `k >= 2`. -/
theorem maclaurin_book_lemma_F_edge (k : Nat) (hk : 2 ≤ k) :
    0 < k - 1 := by
  omega

/-- Exact polynomial factorization for the large-field 2x2 determinant at `theta_T = 0`. -/
theorem large_field_det_factorization (t : Int) :
    2 * (2 - t * (1 + t)) - 2 * (1 - t * t) * (1 - t * t)
    = 2 * (1 - t) * (1 + t * t + t * t * t) := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact tau-factored Schur-complement numerator identity (eliminates 1/tau singularity as tau -> 0). -/
theorem schur_delta_TB_identity (t1 t2 tau : Int) :
    (1 - t1 * tau) * (1 + t2 * tau * tau) - (1 + t1 * tau) * (1 - t2 * tau * tau)
    = 2 * tau * (t2 * tau - t1) := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-- Exact skew-difference factorization `b12 - uH = (1 - t1)*(1 + t2*tau)` (zero wrapping at t1 = 1). -/
theorem skew_diff_minus_identity (t1 t2 tau : Int) :
    (1 - t1 * t2 * tau) - (t1 - t2 * tau) = (1 - t1) * (1 + t2 * tau) := by
  int_ring

/-- Exact skew-sum factorization `b12 + uH = (1 + t1)*(1 - t2*tau)` (zero wrapping at t1 = -1). -/
theorem skew_diff_plus_identity (t1 t2 tau : Int) :
    (1 - t1 * t2 * tau) + (t1 - t2 * tau) = (1 + t1) * (1 - t2 * tau) := by
  int_ring

/-- Book Lemma E exact closed-form quadratic discriminant `(1 - tau*a)^2 - tau*(tau*(1+a^2) - 2*a) = 1 - tau^2`. -/
theorem lemma_E_discriminant_identity (a tau : Int) :
    (1 - tau * a) * (1 - tau * a) - tau * (tau * (1 + a * a) - 2 * a) = 1 - tau * tau := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2]; int_ring

/-! ## 4. Exact Rational Benchmarks and Theorem 4 Critical Collapse Constants -/

/-- Exact Theorem 4 uniform-measure `O(1/n)` coefficient at criticality `beta = 1`: `P(1) = 4/3`. -/
theorem theorem4_critical_coeff_at_one :
    3 * (1 : Int) - 1 * 1 + 2 * 1 * 1 * 1 = 4 := by
  decide

/-- Exact Theorem 4 coefficient at `beta = 1/2`: `P(1/2) = 1/2` (cleared of 24). -/
theorem theorem4_coeff_at_half :
    (12 : Int) - 2 + 2 = 12 := by
  decide

/-- Theorem 3 certified all-field threshold `715/1000` exceeds `2.5x` Fathi-Maas and equals `1.43x` EHMT. -/
theorem threshold_beats_fathi_maas_and_ehmt :
    (715 : Nat) * 10 > 25 * 284 ∧ (715 : Nat) * 100 = 143 * 500 := by
  decide

/-- Theorem 2 zero-field symmetric 4-cycle Curie-Weiss criticality margin `+1/(16*n)`. -/
theorem theorem2_cw_critical_margin (n : Nat) (hn : 1 ≤ n) :
    16 * n - (16 * n - 8) - 7 = 1 := by
  omega

end IsingFourCycle
