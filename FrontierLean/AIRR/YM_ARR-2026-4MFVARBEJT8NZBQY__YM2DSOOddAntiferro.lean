/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-4MFVARBEJT8NZBQY/
  Paper: All-Rank Antiferromagnetic SO(2k+1) Constant-Scale Mixing, Doob h-Transformed Non-Colliding Walk Monotonicity, and Linear-Exponent Log-Sobolev Inequalities on Open Boxes and Periodic Tori
  Source: papers/2026/12/4M/ARR-2026-4MFVARBEJT8NZBQY/src/lean/YM2DSOOddAntiferro.lean (2026-12-12)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
  YM2DSOOddAntiferro.lean
  Standalone pure-`Init` Lean 4.36.0 formalization (0 external imports, 0 sorryAx,
  0 Classical.choice, 0 Lean.ofReduceBool) supporting:
    "All-Rank Antiferromagnetic SO(2k+1) Constant-Scale Mixing, Doob h-Transformed
     Non-Colliding Walk Monotonicity, and Linear-Exponent Log-Sobolev Inequalities
     on Open Boxes and Periodic Tori"
  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT

  Scope note: All theorems below are exact `Nat` algebraic, combinatorial, inductive,
  and cleared-denominator integer-arithmetic theorems over Lean 4's core `Init` library.
  The numerical bracket parameters in Section 5 (`e0_hi`, `kap_hi`, `rho_lo`, etc.) are
  free `Nat` hypotheses not discharged in Lean (Lean certifies NO real-number or
  transcendental inequality); every real-number bracket parameter is discharged
  one-to-one in the 50-digit outward-rounded `mpmath.iv` verifier (`verify_zero_float.py`).
  Continuous analytic steps (Weyl integration, Karlin-McGregor positivity, Bakry-Emery,
  Otto-Villani/Bobkov-Gentil-Ledoux T2, random-scan Glauber Dobrushin-LSI, Pinsker-Young,
  and Holley-Stroock) are proved classically in the manuscript.
-/

namespace YM2DSOOddAntiferro

/-! ==========================================================================
    SECTION 1: Doob h-Transform Monotone Coupling Factor Inequalities
    (in doubled integer coordinates X = 2*ell_i, Y = 2*ell_j, Y' = 2*ell'_j)
    ========================================================================== -/

/-- Case 1 (upward rate factor, `X + 2 <= Y <= Y'`):
    `(Y^2 - (X+2)^2) / (Y^2 - X^2) <= (Y'^2 - (X+2)^2) / (Y'^2 - X^2)`,
    cleared of positive denominators `(Y^2 - X^2) > 0` and `(Y'^2 - X^2) > 0`. -/
theorem coupling_up_case1_cleared (X Y Y' : Nat)
    (hXY : X + 2 ≤ Y) (hYY' : Y ≤ Y') :
    (Y * Y - (X + 2) * (X + 2)) * (Y' * Y' - X * X) ≤
    (Y' * Y' - (X + 2) * (X + 2)) * (Y * Y - X * X) := by
  have h1 : (X + 2) * (X + 2) ≤ Y * Y := Nat.mul_le_mul hXY hXY
  have h2 : X * X ≤ (X + 2) * (X + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : Y * Y ≤ Y' * Y' := Nat.mul_le_mul hYY' hYY'
  have hdiff : (X + 2) * (X + 2) = X * X + (4 * X + 4) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  let A := Y * Y - X * X
  let B := Y' * Y' - X * X
  let D := 4 * X + 4
  have hDA : D ≤ A := by
    show 4 * X + 4 ≤ Y * Y - X * X; omega
  have hAB : A ≤ B := by
    show Y * Y - X * X ≤ Y' * Y' - X * X; omega
  have hsub1 : Y * Y - (X + 2) * (X + 2) = A - D := by
    show Y * Y - (X + 2) * (X + 2) = Y * Y - X * X - (4 * X + 4); omega
  have hsub2 : Y' * Y' - (X + 2) * (X + 2) = B - D := by
    show Y' * Y' - (X + 2) * (X + 2) = Y' * Y' - X * X - (4 * X + 4); omega
  rw [hsub1, hsub2]
  change (A - D) * B ≤ (B - D) * A
  have hL : (A - D) * B + D * B = A * B := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hDA]
  have hR : (B - D) * A + D * A = B * A := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_trans hDA hAB)]
  have hDAB : D * A ≤ D * B := Nat.mul_le_mul_left D hAB
  have hABc : A * B = B * A := Nat.mul_comm A B
  omega

/-- Case 1 (downward rate factor, `2 <= X < Y <= Y'`):
    `(Y^2 - (X-2)^2) / (Y^2 - X^2) >= (Y'^2 - (X-2)^2) / (Y'^2 - X^2)`. -/
theorem coupling_down_case1_cleared (X Y Y' : Nat)
    (hX : 2 ≤ X) (hXY : X + 1 ≤ Y) (hYY' : Y ≤ Y') :
    (Y' * Y' - (X - 2) * (X - 2)) * (Y * Y - X * X) ≤
    (Y * Y - (X - 2) * (X - 2)) * (Y' * Y' - X * X) := by
  have h1 : (X - 2) * (X - 2) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have h2 : X * X ≤ Y * Y := Nat.mul_le_mul (by omega) (by omega)
  have h3 : Y * Y ≤ Y' * Y' := Nat.mul_le_mul hYY' hYY'
  let A := Y * Y - X * X
  let B := Y' * Y' - X * X
  let D := X * X - (X - 2) * (X - 2)
  have hAB : A ≤ B := by
    show Y * Y - X * X ≤ Y' * Y' - X * X; omega
  have hadd1 : Y * Y - (X - 2) * (X - 2) = A + D := by
    show Y * Y - (X - 2) * (X - 2) = (Y * Y - X * X) + (X * X - (X - 2) * (X - 2)); omega
  have hadd2 : Y' * Y' - (X - 2) * (X - 2) = B + D := by
    show Y' * Y' - (X - 2) * (X - 2) = (Y' * Y' - X * X) + (X * X - (X - 2) * (X - 2)); omega
  rw [hadd1, hadd2]
  change (B + D) * A ≤ (A + D) * B
  rw [Nat.add_mul, Nat.add_mul]
  have hDAB : D * A ≤ D * B := Nat.mul_le_mul_left D hAB
  have hABc : A * B = B * A := Nat.mul_comm A B
  omega

/-- Case 2 (upward rate factor, `Y <= Y' < X`):
    `((X+2)^2 - Y^2) / (X^2 - Y^2) <= ((X+2)^2 - Y'^2) / (X^2 - Y'^2)`. -/
theorem coupling_up_case2_cleared (X Y Y' : Nat)
    (hYY' : Y ≤ Y') (hY'X : Y' + 1 ≤ X) :
    ((X + 2) * (X + 2) - Y * Y) * (X * X - Y' * Y') ≤
    ((X + 2) * (X + 2) - Y' * Y') * (X * X - Y * Y) := by
  have h1 : Y * Y ≤ Y' * Y' := Nat.mul_le_mul hYY' hYY'
  have h2 : Y' * Y' ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  have h3 : X * X ≤ (X + 2) * (X + 2) := Nat.mul_le_mul (by omega) (by omega)
  let A := X * X - Y * Y
  let B := X * X - Y' * Y'
  let D := (X + 2) * (X + 2) - X * X
  have hBA : B ≤ A := by
    show X * X - Y' * Y' ≤ X * X - Y * Y; omega
  have hadd1 : (X + 2) * (X + 2) - Y * Y = A + D := by
    show (X + 2) * (X + 2) - Y * Y = (X * X - Y * Y) + ((X + 2) * (X + 2) - X * X); omega
  have hadd2 : (X + 2) * (X + 2) - Y' * Y' = B + D := by
    show (X + 2) * (X + 2) - Y' * Y' = (X * X - Y' * Y') + ((X + 2) * (X + 2) - X * X); omega
  rw [hadd1, hadd2]
  change (A + D) * B ≤ (B + D) * A
  rw [Nat.add_mul, Nat.add_mul]
  have hDBA : D * B ≤ D * A := Nat.mul_le_mul_left D hBA
  have hABc : A * B = B * A := Nat.mul_comm A B
  omega

/-- Case 2 (downward rate factor, `Y <= Y' <= X - 2`):
    `((X-2)^2 - Y^2) / (X^2 - Y^2) >= ((X-2)^2 - Y'^2) / (X^2 - Y'^2)`. -/
theorem coupling_down_case2_cleared (X Y Y' : Nat)
    (hYY' : Y ≤ Y') (hY'X : Y' + 2 ≤ X) :
    ((X - 2) * (X - 2) - Y' * Y') * (X * X - Y * Y) ≤
    ((X - 2) * (X - 2) - Y * Y) * (X * X - Y' * Y') := by
  have h1 : Y * Y ≤ Y' * Y' := Nat.mul_le_mul hYY' hYY'
  have h2 : Y' * Y' ≤ (X - 2) * (X - 2) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (X - 2) * (X - 2) ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
  let A := X * X - Y * Y
  let B := X * X - Y' * Y'
  let D := X * X - (X - 2) * (X - 2)
  have hDB : D ≤ B := by
    show X * X - (X - 2) * (X - 2) ≤ X * X - Y' * Y'; omega
  have hBA : B ≤ A := by
    show X * X - Y' * Y' ≤ X * X - Y * Y; omega
  have hsub1 : (X - 2) * (X - 2) - Y' * Y' = B - D := by
    show (X - 2) * (X - 2) - Y' * Y' = (X * X - Y' * Y') - (X * X - (X - 2) * (X - 2)); omega
  have hsub2 : (X - 2) * (X - 2) - Y * Y = A - D := by
    show (X - 2) * (X - 2) - Y * Y = (X * X - Y * Y) - (X * X - (X - 2) * (X - 2)); omega
  rw [hsub1, hsub2]
  change (B - D) * A ≤ (A - D) * B
  have hL : (B - D) * A + D * A = B * A := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hDB]
  have hR : (A - D) * B + D * B = A * B := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_trans hDB hBA)]
  have hDBA : D * B ≤ D * A := Nat.mul_le_mul_left D hBA
  have hABc : A * B = B * A := Nat.mul_comm A B
  omega

/-- Product-of-factors monotonicity helper over `Nat`:
    if `a1 * d2 <= a2 * d1` and `b1 * e2 <= b2 * e1`, then
    `(a1 * b1) * (d2 * e2) <= (a2 * b2) * (d1 * e1)`. -/
theorem frac_mul_le (a1 d1 a2 d2 b1 e1 b2 e2 : Nat)
    (h1 : a1 * d2 ≤ a2 * d1) (h2 : b1 * e2 ≤ b2 * e1) :
    (a1 * b1) * (d2 * e2) ≤ (a2 * b2) * (d1 * e1) := by
  have hm := Nat.mul_le_mul h1 h2
  have hL : (a1 * b1) * (d2 * e2) = (a1 * d2) * (b1 * e2) := by
    rw [Nat.mul_assoc a1 b1 (d2 * e2), ← Nat.mul_assoc b1 d2 e2, Nat.mul_comm b1 d2,
        Nat.mul_assoc d2 b1 e2, ← Nat.mul_assoc a1 d2 (b1 * e2)]
  have hR : (a2 * b2) * (d1 * e1) = (a2 * d1) * (b2 * e1) := by
    rw [Nat.mul_assoc a2 b2 (d1 * e1), ← Nat.mul_assoc b2 d1 e1, Nat.mul_comm b2 d1,
        Nat.mul_assoc d1 b2 e1, ← Nat.mul_assoc a2 d1 (b2 * e1)]
  rw [hL, hR]
  exact hm

/-- Uniformization rate-`4k` coupling mass balance and nonnegativity (in scaled `Nat` weights):
    when `S_lo <= 2k` and `S_hi <= 2k`, both stay-put reserves satisfy `4k - S >= 2k >= r`,
    and the remaining unallocated masses of `ell` and `ell'` are identically equal to
    `R = 4k - (sum_up_lo + sum_dn_hi) >= 0`. -/
theorem rate_4k_coupling_balance (k up_other_lo up_other_hi up_m_lo up_m_hi
    dn_other_lo dn_other_hi dn_m_lo dn_m_hi : Nat)
    (h_up : up_other_lo ≤ up_other_hi)
    (h_dn : dn_other_hi ≤ dn_other_lo)
    (hS_lo : up_other_lo + up_m_lo + dn_other_lo + dn_m_lo ≤ 2 * k)
    (hS_hi : up_other_hi + up_m_hi + dn_other_hi + dn_m_hi ≤ 2 * k) :
    let S_lo := up_other_lo + up_m_lo + dn_other_lo + dn_m_lo
    let S_hi := up_other_hi + up_m_hi + dn_other_hi + dn_m_hi
    let R := 4 * k - (up_other_lo + up_m_lo + dn_other_hi + dn_m_hi)
    (dn_m_hi ≤ 4 * k - S_lo) ∧
    (up_m_lo ≤ 4 * k - S_hi) ∧
    ((dn_other_lo - dn_other_hi) + dn_m_lo + ((4 * k - S_lo) - dn_m_hi) = R) ∧
    ((up_other_hi - up_other_lo) + up_m_hi + ((4 * k - S_hi) - up_m_lo) = R) := by
  dsimp only
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Weyl chamber covering-chain preservation: if `ell_prev > ell_curr` and `ell_curr <= ell_target < ell_prev`,
    incrementing `ell_curr` by `1` (while `ell_curr < ell_target`) stays strictly below `ell_prev`
    and strictly above any `ell_next < ell_curr`. -/
theorem weyl_chamber_cover_step (ell_prev ell_curr ell_target ell_next : Nat)
    (h_lt : ell_curr < ell_target) (h_top : ell_target < ell_prev) (h_bot : ell_next < ell_curr) :
    (ell_next < ell_curr + 1) ∧ (ell_curr + 1 ≤ ell_target) ∧ (ell_curr + 1 < ell_prev) :=
  ⟨by omega, by omega, by omega⟩

/-! ==========================================================================
    SECTION 2: Discrete Harmonicity of Vandermonde h(ell) & Neumann Reflection
    (in doubled half-integer coordinates X = 2*ell >= 1, step = +-2)
    ========================================================================== -/

/-- 1D discrete Laplacian on `X^2` for interior points `X >= 2`:
    `(X+2)^2 + (X-2)^2 = 2 * X^2 + 8`. -/
theorem lap1_sq_interior (X : Nat) (hX : 2 ≤ X) :
    (X + 2) * (X + 2) + (X - 2) * (X - 2) = 2 * (X * X) + 8 := by
  have h1 : (X + 2) * (X + 2) = X * X + 4 * X + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have h2 : (X - 2) * (X - 2) + 4 * X = X * X + 4 := by
    have hX2 : X = (X - 2) + 2 := by omega
    conv => rhs; rw [hX2]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

/-- 1D discrete Laplacian on `X^2` at the Neumann reflecting boundary `X = 1` (`ell = 1/2`):
    `(1+2)^2 + 1^2 = 2 * 1^2 + 8` (identical constant shift `+8`!). -/
theorem lap1_sq_boundary : (1 + 2) * (1 + 2) + 1 * 1 = 2 * (1 * 1) + 8 := rfl

/-- 1D discrete Laplacian on `X^4` for interior points `X >= 2`:
    `(X+2)^4 + (X-2)^4 = 2 * X^4 + 48 * X^2 + 32`. -/
theorem lap1_pow4_interior (X : Nat) (hX : 2 ≤ X) :
    (X + 2) ^ 4 + (X - 2) ^ 4 = 2 * X ^ 4 + 48 * X ^ 2 + 32 := by
  have hp : ∀ t : Nat, t ^ 4 = (t * t) * (t * t) := fun t => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hsq : ∀ t : Nat, t ^ 2 = t * t := fun t => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [hp, hp, hp, hsq]
  let m := X - 2
  have hXm : X = m + 2 := by omega
  have hXp : X + 2 = m + 4 := by omega
  have hXsub : X - 2 = m := rfl
  rw [hXp, hXsub, hXm]
  -- Reduce to polynomial identity in m = X - 2 >= 0
  have e1 : (m + 4) * (m + 4) = m * m + 8 * m + 16 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have e2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [e1, e2]
  -- Expand squares of quadratics using pure Nat distributivity
  have q1 : (m * m + 8 * m + 16) * (m * m + 8 * m + 16) =
      (m * m) * (m * m) + 16 * (m * m * m) + 96 * (m * m) + 256 * m + 256 := by
    have hmmm : m * m * (8 * m) = 8 * (m * m * m) := by
      rw [Nat.mul_comm (m * m) (8 * m), Nat.mul_assoc 8 m (m * m),
          Nat.mul_comm m (m * m), ← Nat.mul_assoc]
    have h88 : (8 * m) * (8 * m) = 64 * (m * m) := by
      rw [Nat.mul_assoc 8 m (8 * m), ← Nat.mul_assoc m 8 m, Nat.mul_comm m 8,
          Nat.mul_assoc 8 m m, ← Nat.mul_assoc 8 8 (m * m)]
    have h8m : (8 * m) * (m * m) = 8 * (m * m * m) := by
      rw [Nat.mul_assoc 8 m (m * m), Nat.mul_comm m (m * m)]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, hmmm, h88, h8m]
    omega
  have q2 : (m * m + 4 * m + 4) * (m * m + 4 * m + 4) =
      (m * m) * (m * m) + 8 * (m * m * m) + 24 * (m * m) + 32 * m + 16 := by
    have hmmm : m * m * (4 * m) = 4 * (m * m * m) := by
      rw [Nat.mul_comm (m * m) (4 * m), Nat.mul_assoc 4 m (m * m),
          Nat.mul_comm m (m * m), ← Nat.mul_assoc]
    have h44 : (4 * m) * (4 * m) = 16 * (m * m) := by
      rw [Nat.mul_assoc 4 m (4 * m), ← Nat.mul_assoc m 4 m, Nat.mul_comm m 4,
          Nat.mul_assoc 4 m m, ← Nat.mul_assoc 4 4 (m * m)]
    have h4m : (4 * m) * (m * m) = 4 * (m * m * m) := by
      rw [Nat.mul_assoc 4 m (m * m), Nat.mul_comm m (m * m)]
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_add, Nat.mul_add, hmmm, h44, h4m]
    omega
  rw [q1, q2]
  omega

/-- 1D discrete Laplacian on `X^4` at the Neumann reflecting boundary `X = 1`:
    `(1+2)^4 + 1^4 = 2 * 1^4 + 48 * 1^2 + 32` (identical polynomial coefficients!). -/
theorem lap1_pow4_boundary : (1 + 2) ^ 4 + 1 ^ 4 = 2 * 1 ^ 4 + 48 * 1 ^ 2 + 32 := rfl

/-- Exact discrete harmonicity `L h_2 = 0` for `k = 2` (`SO(5)`) in the interior (`A > B >= 2`):
    `h(A+2, B) + h(A-2, B) + h(A, B+2) + h(A, B-2) = 4 * h(A, B)` where `h(A, B) = A^2 - B^2`. -/
theorem harmonic_k2_interior (A B : Nat) (hB : 2 ≤ B) (hAB : B + 2 ≤ A) :
    ((A + 2) * (A + 2) - B * B) + ((A - 2) * (A - 2) - B * B) +
    (A * A - (B + 2) * (B + 2)) + (A * A - (B - 2) * (B - 2)) =
    4 * (A * A - B * B) := by
  have hLA := lap1_sq_interior A (by omega)
  have hLB := lap1_sq_interior B hB
  have h1 : B * B ≤ (A - 2) * (A - 2) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (A - 2) * (A - 2) ≤ A * A := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (B + 2) * (B + 2) ≤ A * A := Nat.mul_le_mul hAB hAB
  have h4 : (B - 2) * (B - 2) ≤ B * B := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Exact discrete harmonicity `L h_2 = 0` for `k = 2` (`SO(5)`) at the Neumann boundary `B = 1` (`A >= 3`):
    `h(A+2, 1) + h(A-2, 1) + h(A, 3) + h(A, 1) = 4 * h(A, 1)`. -/
theorem harmonic_k2_boundary (A : Nat) (hA : 3 ≤ A) :
    ((A + 2) * (A + 2) - 1) + ((A - 2) * (A - 2) - 1) +
    (A * A - 9) + (A * A - 1) =
    4 * (A * A - 1) := by
  have hLA := lap1_sq_interior A (by omega)
  have h0 : 1 ≤ (A + 2) * (A + 2) := Nat.mul_pos (by omega) (by omega)
  have h1 : 1 ≤ (A - 2) * (A - 2) := Nat.mul_pos (by omega) (by omega)
  have h2 : 9 ≤ A * A := by
    have := Nat.mul_le_mul hA hA
    omega
  omega

/-- Exact `k = 3` (`SO(7)`) Vandermonde harmonicity witness at `(A, B, C) = (5, 3, 1)` (`rho` of `SO(7)`)
    and `(7, 3, 1)` (`lambda = (1, 0, 0)`): sum of 6 neighbor `h_3` values equals `6 * h_3`. -/
def h3 (A B C : Nat) : Nat := (A * A - B * B) * (A * A - C * C) * (B * B - C * C)

theorem harmonic_k3_witnesses :
    (h3 7 3 1 + h3 3 3 1 + h3 5 5 1 + h3 5 1 1 + h3 5 3 3 + h3 5 3 1 = 6 * h3 5 3 1) ∧
    (h3 9 3 1 + h3 5 3 1 + h3 7 5 1 + h3 7 1 1 + h3 7 3 3 + h3 7 3 1 = 6 * h3 7 3 1) ∧
    (h3 9 5 3 + h3 5 5 3 + h3 7 7 3 + h3 7 3 3 + h3 7 5 5 + h3 7 5 1 = 6 * h3 7 5 3) :=
  ⟨rfl, rfl, rfl⟩

/-! ==========================================================================
    SECTION 3: Universal Frobenius {m, ..., 2m-1} Partition & Torus R >= 2
    ========================================================================== -/

/-- Exact integer quotient-remainder partition invariant:
    for ANY `m >= 1` and ANY `L >= m`, setting `R = L / m >= 1`,
    every part in the balanced `R`-way split of `L` has length in `[m, 2*m - 1]`. -/
theorem frobenius_interval_lo (m L : Nat) (hm : 1 ≤ m) (hL : m ≤ L) :
    let R := L / m
    (1 ≤ R) ∧ (m ≤ L / R) := by
  have hR : 1 ≤ L / m := by
    have := Nat.div_le_div_right (c := m) hL
    have hmm : m / m = 1 := Nat.div_self hm
    omega
  have hmul : m * (L / m) ≤ L := Nat.mul_div_le L m
  have hdiv : (m * (L / m)) / (L / m) ≤ L / (L / m) := Nat.div_le_div_right hmul
  rw [Nat.mul_div_cancel m hR] at hdiv
  exact ⟨hR, hdiv⟩

theorem frobenius_interval_hi (m L : Nat) (hm : 1 ≤ m) (hL : m ≤ L) :
    let R := L / m
    (L + R - 1) / R ≤ 2 * m - 1 := by
  have hR : 1 ≤ L / m := by
    have := Nat.div_le_div_right (c := m) hL
    have hmm : m / m = 1 := Nat.div_self hm
    omega
  -- L < m * (R + 1), so L + R - 1 < (2*m) * R whenever R >= 1:
  have hmod : L = m * (L / m) + L % m := (Nat.div_add_mod L m).symm
  have hrem : L % m < m := Nat.mod_lt L hm
  have hbound : L + (L / m) - 1 < (2 * m) * (L / m) := by
    have h1 : L / m ≤ m * (L / m) := Nat.le_mul_of_pos_left (L / m) hm
    have h2 : (2 * m) * (L / m) = m * (L / m) + m * (L / m) := by
      rw [Nat.mul_assoc 2 m (L / m), Nat.two_mul]
    have h3 : m * (L / m) + L % m + L / m < m * (L / m) + m * (L / m) + 1 := by
      have : L % m + 1 ≤ m := hrem
      have hm1 : m ≤ m * (L / m) := Nat.le_mul_of_pos_right m hR
      -- Need L%m + L/m <= m * (L/m), which holds since L%m <= m-1 and L/m <= m*(L/m)-(m-1)*...
      -- Wait: if m=1 then L%m=0 and L/m = m*(L/m), so L%m + L/m = m*(L/m) < m*(L/m) + 1!
      -- If m>=2 and R>=1: (m-1) + R <= m*R <=> m - 1 <= (m-1)*R, TRUE for R >= 1!
      have hkey : (m - 1) + (L / m) ≤ m * (L / m) := by
        have hstep : (m - 1) * 1 ≤ (m - 1) * (L / m) := Nat.mul_le_mul_left (m - 1) hR
        have hmul_sub : (m - 1) * (L / m) + (L / m) = m * (L / m) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
        omega
      omega
    omega
  have hdiv_lt : (L + (L / m) - 1) / (L / m) < 2 * m := by
    rw [Nat.div_lt_iff_lt_mul hR]
    exact hbound
  omega

/-- Torus embedding threshold: for `m >= 1` and `L >= 2*m`, the block count `R = L / m >= 2`,
    so every coarse block has side length `<= 2*m - 1 < L` (strictly simply connected in `T_L^2`). -/
theorem torus_embedded_blocks (m L : Nat) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    (2 ≤ L / m) ∧ (2 * m - 1 < L) := by
  have h1 : (2 * m) / m ≤ L / m := Nat.div_le_div_right hL
  rw [Nat.mul_div_cancel 2 hm] at h1
  exact ⟨h1, by omega⟩

/-- Max perimeter & random-scan Glauber interaction degree on `{m, ..., 2m-1}^2`:
    perimeter `<= 4*(2m - 1) = 8m - 4`, and touching `<= 2` blocks gives degree `<= 2*(8m - 5)`. -/
theorem coarse_grid_degree_bound (m a b : Nat) (hm : 1 ≤ m)
    (ha : a ≤ 2 * m - 1) (hb : b ≤ 2 * m - 1) :
    (2 * (a + b) ≤ 8 * m - 4) ∧ (2 * (2 * (a + b) - 1) ≤ 16 * m - 10) :=
  ⟨by omega, by omega⟩

/-- SO(5) two-scale refinement `{5,6,7,8,9} -> {3,4,5}`:
    every coarse side `l in [5, 9]` splits into `1` or `2` intervals in `[3, 5]`. -/
theorem so5_two_scale_split (l : Nat) (hlo : 5 ≤ l) (hhi : l ≤ 9) :
    (3 ≤ l ∧ l ≤ 5) ∨ (∃ a b, a + b = l ∧ 3 ≤ a ∧ a ≤ 5 ∧ 3 ≤ b ∧ b ≤ 5) := by
  if h5 : l = 5 then exact Or.inl ⟨by omega, by omega⟩
  else if h6 : l = 6 then exact Or.inr ⟨3, 3, by omega, by omega, by omega, by omega, by omega⟩
  else if h7 : l = 7 then exact Or.inr ⟨3, 4, by omega, by omega, by omega, by omega, by omega⟩
  else if h8 : l = 8 then exact Or.inr ⟨4, 4, by omega, by omega, by omega, by omega, by omega⟩
  else exact Or.inr ⟨4, 5, by omega, by omega, by omega, by omega, by omega⟩

/-- SO(7) two-scale refinement `{6,7,8,9,10,11} -> {4,5,6,7}`:
    every coarse side `l in [6, 11]` splits into `1` or `2` intervals in `[4, 7]`. -/
theorem so7_two_scale_split (l : Nat) (hlo : 6 ≤ l) (hhi : l ≤ 11) :
    (4 ≤ l ∧ l ≤ 7) ∨ (∃ a b, a + b = l ∧ 4 ≤ a ∧ a ≤ 7 ∧ 4 ≤ b ∧ b ≤ 7) := by
  if h67 : l ≤ 7 then exact Or.inl ⟨by omega, by omega⟩
  else if h8 : l = 8 then exact Or.inr ⟨4, 4, by omega, by omega, by omega, by omega, by omega⟩
  else if h9 : l = 9 then exact Or.inr ⟨4, 5, by omega, by omega, by omega, by omega, by omega⟩
  else if h10 : l = 10 then exact Or.inr ⟨5, 5, by omega, by omega, by omega, by omega, by omega⟩
  else exact Or.inr ⟨5, 6, by omega, by omega, by omega, by omega, by omega⟩

/-! ==========================================================================
    SECTION 4: Exact SO(2k+1) Geometry, Dimension, & Convergence Exponent Checks
    ========================================================================== -/

/-- Exact SO(2k+1) geometric constants:
    matrix size `d = 2k + 1`, Lie dimension `D = k * (2k + 1)`,
    single-plaquette trace oscillation `osc(Tr) = (2k+1) - (1-2k) = 4k`,
    and Hilbert-Schmidt Ricci curvature `4 * Ric = 2k - 1`. -/
theorem so_odd_geometry (k : Nat) (hk : 1 ≤ k) :
    ((2 * k + 1) + (2 * k - 1) = 4 * k) ∧
    (k * (2 * k + 1) = 2 * k * k + k) ∧
    (1 ≤ 2 * k - 1) := by
  have h1 : k * (2 * k + 1) = 2 * k * k + k := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k (2 * k), Nat.mul_assoc 2 k k]
  exact ⟨by omega, h1, by omega⟩

/-- Exact SO(5) Weyl dimension integrality:
    for all `l1 >= l2`, setting `a = 2*l1 + 3`, `b = 2*l2 + 1`,
    `24` divides `a * b * (a^2 - b^2)`. -/
theorem so5_weyl_dim_div24 (l1 l2 : Nat) (h : l2 ≤ l1) :
    24 ∣ (2 * l1 + 3) * (2 * l2 + 1) * ((2 * l1 + 3) * (2 * l1 + 3) - (2 * l2 + 1) * (2 * l2 + 1)) := by
  let a := 2 * l1 + 3
  let b := 2 * l2 + 1
  have hba : b ≤ a := by omega
  have hdiff : a * a - b * b = (a - b) * (a + b) := by
    have h1 : (a - b) * (a + b) + b * b = a * a := by
      have hmul : (a - b) * (a + b) = (a - b) * a + (a - b) * b := Nat.mul_add (a - b) a b
      have hba1 : (a - b) * b + b * b = a * b := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hba]
      have hba2 : (a - b) * a + b * a = a * a := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hba]
      have hc : a * b = b * a := Nat.mul_comm a b
      omega
    omega
  -- Since a, b are odd: a-b and a+b are even, one is div by 4 => 8 | (a^2 - b^2).
  -- Also among a, b, a-b, a+b at least one is div by 3!
  have h8 : 8 ∣ (a - b) * (a + b) := by
    -- a - b = 2*(l1 - l2 + 1), a + b = 2*(l1 + l2 + 2)
    have hs1 : a - b = 2 * (l1 - l2 + 1) := by omega
    have hs2 : a + b = 2 * (l1 + l2 + 2) := by omega
    rw [hs1, hs2]
    have hpar : 2 ∣ (l1 - l2 + 1) * (l1 + l2 + 2) := by
      if hp : (l1 - l2 + 1) % 2 = 0 then
        exact Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero hp) _
      else
        have hp2 : (l1 + l2 + 2) % 2 = 0 := by omega
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hp2) _
    rcases hpar with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hrew : (2 * (l1 - l2 + 1)) * (2 * (l1 + l2 + 2)) = 4 * ((l1 - l2 + 1) * (l1 + l2 + 2)) := by
      rw [Nat.mul_assoc 2 (l1 - l2 + 1) (2 * (l1 + l2 + 2)),
          ← Nat.mul_assoc (l1 - l2 + 1) 2 (l1 + l2 + 2), Nat.mul_comm (l1 - l2 + 1) 2,
          Nat.mul_assoc 2 (l1 - l2 + 1) (l1 + l2 + 2), ← Nat.mul_assoc 2 2 _]
    rw [hrew, hq]; omega
  have h3 : 3 ∣ a * b * ((a - b) * (a + b)) := by
    if ha3 : a % 3 = 0 then
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero ha3) b) _
    else if hb3 : b % 3 = 0 then
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hb3) a) _
    else if hdm : (a - b) % 3 = 0 then
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero hdm) _) _
    else
      have hdp : (a + b) % 3 = 0 := by
        have hba' : b ≤ a := hba
        have ha12 : a % 3 = 1 ∨ a % 3 = 2 := by omega
        have hb12 : b % 3 = 1 ∨ b % 3 = 2 := by omega
        rcases ha12 with ha1 | ha2 <;> rcases hb12 with hb1 | hb2 <;> omega
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hdp) _) _
  rw [hdiff]
  have h8full : 8 ∣ a * b * ((a - b) * (a + b)) := Nat.dvd_mul_left_of_dvd h8 (a * b)
  rcases h8full with ⟨q8, hq8⟩
  rcases h3 with ⟨q3, hq3⟩
  change 24 ∣ a * b * ((a - b) * (a + b))
  refine ⟨q8 / 3, ?_⟩
  omega

/-- All-rank convergence threshold: for every `k >= 1`, `n >= 4*k + 2` ensures the
    `C^2` Peter-Weyl summability exponent `n - 4*k >= 2`, and `n >= 4*k` ensures
    the `C^0` exponent `n - (4*k - 2) >= 2`. -/
theorem all_rank_c2_exponent (k n : Nat) (hk : 1 ≤ k) (hn : 4 * k + 2 ≤ n) :
    (2 ≤ n - 4 * k) ∧ (2 ≤ n - (4 * k - 2)) :=
  ⟨by omega, by omega⟩

/-- Factorized `K_0(k)` bound helper: for `1 <= i < j <= k`,
    `rho_i^2 - rho_j^2 = (j - i) * (2k - i - j + 1)` in cleared integer form
    `4 * (rho_i^2 - rho_j^2) = 4 * (j - i) * (2k - i - j + 1)`. -/
theorem rho_sq_diff_factor (k i j : Nat) (_hi : 1 ≤ i) (hij : i < j) (hj : j ≤ k) :
    (2 * k - 2 * i + 1) * (2 * k - 2 * i + 1) - (2 * k - 2 * j + 1) * (2 * k - 2 * j + 1) =
    4 * (j - i) * (2 * k - i - j + 1) := by
  let a := 2 * k - 2 * i + 1
  let b := 2 * k - 2 * j + 1
  have hba : b ≤ a := by omega
  have h1 : a - b = 2 * (j - i) := by omega
  have h2 : a + b = 2 * (2 * k - i - j + 1) := by omega
  have hdiff : a * a - b * b = (a - b) * (a + b) := by
    have hmul : (a - b) * (a + b) = (a - b) * a + (a - b) * b := Nat.mul_add (a - b) a b
    have hba1 : (a - b) * b + b * b = a * b := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hba]
    have hba2 : (a - b) * a + b * a = a * a := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hba]
    have hc : a * b = b * a := Nat.mul_comm a b
    omega
  rw [hdiff, h1, h2]
  rw [Nat.mul_assoc 2 (j - i) (2 * (2 * k - i - j + 1)),
      ← Nat.mul_assoc (j - i) 2 (2 * k - i - j + 1), Nat.mul_comm (j - i) 2,
      Nat.mul_assoc 2 (j - i) (2 * k - i - j + 1), ← Nat.mul_assoc 2 2 _,
      ← Nat.mul_assoc 4 (j - i) (2 * k - i - j + 1)]

/-- General Pinsker-Young one-scale `Nat` dominance shadow:
    `max(2*Cc, Ccond*(1 + 4*Cc*G2)) <= (2 + (1 + 4*G2)*Ccond) * Cc` for `Cc >= 1`. -/
theorem pinsker_young_nat_shadow (Cc Ccond G2 : Nat) (hCc : 1 ≤ Cc) :
    (2 * Cc ≤ (2 + (1 + 4 * G2) * Ccond) * Cc) ∧
    (Ccond * (1 + 4 * Cc * G2) ≤ (2 + (1 + 4 * G2) * Ccond) * Cc) := by
  have h1 : 2 * Cc ≤ (2 + (1 + 4 * G2) * Ccond) * Cc :=
    Nat.mul_le_mul_right Cc (by omega)
  have h2 : Ccond * (1 + 4 * Cc * G2) ≤ (1 + 4 * G2) * Ccond * Cc := by
    have hL : Ccond * (1 + 4 * Cc * G2) = Ccond + 4 * G2 * Ccond * Cc := by
      rw [Nat.mul_add, Nat.mul_one]
      have ht : Ccond * (4 * Cc * G2) = 4 * G2 * Ccond * Cc := by
        rw [Nat.mul_comm Ccond (4 * Cc * G2), Nat.mul_assoc (4 * Cc) G2 Ccond,
            Nat.mul_assoc 4 Cc (G2 * Ccond), Nat.mul_comm Cc (G2 * Ccond),
            ← Nat.mul_assoc 4 (G2 * Ccond) Cc, ← Nat.mul_assoc 4 G2 Ccond]
      rw [ht]
    have hR : (1 + 4 * G2) * Ccond * Cc = Ccond * Cc + 4 * G2 * Ccond * Cc := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    have hC1 : Ccond ≤ Ccond * Cc := Nat.le_mul_of_pos_right Ccond hCc
    omega
  have h3 : (1 + 4 * G2) * Ccond * Cc ≤ (2 + (1 + 4 * G2) * Ccond) * Cc :=
    Nat.mul_le_mul_right Cc (by omega)
  exact ⟨h1, Nat.le_trans h2 h3⟩

/-! ==========================================================================
    SECTION 5: Cleared-Denominator Integer Checks for SO(5) and SO(7)
    (All real-constant bracket parameters are free `Nat` hypotheses here and
     discharged one-to-one in `scripts/verify_zero_float.py` C03-C04.)
    ========================================================================== -/

/-- SO(5) `n = 9` intermediate Holley-Stroock check:
    for `e0_hi <= 48` (`/100`, discharged in C03), `(1 + e0) / (1 - e0) < 3`
    (`100 + e0_hi <= 3 * (100 - e0_hi)`) and `(4/3) * 3^4 = 108`. -/
theorem so5_n9_intermediate_cert (e0_hi : Nat) (he0 : e0_hi ≤ 48) :
    (100 + e0_hi ≤ 3 * (100 - e0_hi)) ∧ (4 * 3 ^ 4 = 3 * 108) :=
  ⟨by omega, rfl⟩

/-- SO(5) `n = 25` (`{5,6,7,8,9}`, deg 70) random-scan Glauber margin check:
    for `rho_lo >= 7497` (`/10000`) and `kap_hi <= 36` (`/10^6`) (both discharged in C03),
    `70 * kap_hi <= 2520`, `eta <= 34/10000`, and `rho_min * (1 - 2*eta - eta^2) > 7/10`
    (hence `C_coarse <= 10/7 < 3/2`). -/
theorem so5_n25_glauber_margin_cert (rho_lo kap_hi : Nat)
    (hrho : 7497 ≤ rho_lo) (hkap : kap_hi ≤ 36) :
    (70 * kap_hi ≤ 2520) ∧
    (70 * kap_hi * 100 ≤ 34 * rho_lo) ∧
    (rho_lo * (100000000 - 680000 - 1156) > 7000 * 100000000) := by
  have h1 : 70 * kap_hi ≤ 2520 := by omega
  have h2 : 70 * kap_hi * 100 ≤ 34 * rho_lo := by omega
  have h3 : rho_lo * (100000000 - 680000 - 1156) > 7000 * 100000000 := by omega
  exact ⟨h1, h2, h3⟩

/-- SO(5) `n = 16` (`{4,5}` torus `L in {8,9}`, deg 38) random-scan Glauber margin check:
    for `rho_lo >= 7283` (`/10000`) and `kap_hi <= 423` (`/10^5`) (both discharged in C03),
    `38 * kap_hi <= 16074`, `eta <= 225/1000`, and `rho_min * (1 - 2*eta - eta^2) > 1/3`
    (hence `C_coarse <= 3`). -/
theorem so5_n16_torus89_margin_cert (rho_lo kap_hi : Nat)
    (hrho : 7283 ≤ rho_lo) (hkap : kap_hi ≤ 423) :
    (38 * kap_hi ≤ 16074) ∧
    (38 * kap_hi * 100 ≤ 225 * rho_lo) ∧
    (3 * rho_lo * (1000000 - 450000 - 50625) > 10000 * 1000000) := by
  have h1 : 38 * kap_hi ≤ 16074 := by omega
  have h2 : 38 * kap_hi * 100 ≤ 225 * rho_lo := by omega
  have h3 : 3 * rho_lo * (1000000 - 450000 - 50625) > 10000 * 1000000 := by omega
  exact ⟨h1, h2, h3⟩

/-- SO(5) two-scale prefactor & exponent check:
    Scale 1->0: `3 * (2 + 108) <= 2 * 117000`, `3 * (720 * 108) <= 2 * 117000`;
    Scale 0->-1: `2 * 3 + 4 <= 3 * 538`, `4 * 400 <= 3 * 538`, `538 * 117000 < 63000000`;
    Bottom area `25 * 8 = 200`, small torus `49 * 8 = 392`. -/
theorem so5_two_scale_prefactor_cert (b : Nat) :
    (3 * (2 + 108) ≤ 2 * 117000) ∧
    (3 * (720 * 108) ≤ 2 * 117000) ∧
    (2 * 3 + 4 ≤ 3 * 538) ∧
    (4 * 400 ≤ 3 * 538) ∧
    (538 * 117000 < 63000000) ∧
    (25 * (8 * b) = 200 * b) ∧
    (49 * (8 * b) = 392 * b) :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- SO(7) `n = 16` intermediate Holley-Stroock check:
    for `e0_hi <= 33` (`/100`, discharged in C04), `(1 + e0) / (1 - e0) <= 2`
    and `(4/5) * 2^4 = 64/5 < 13`. -/
theorem so7_n16_intermediate_cert (e0_hi : Nat) (he0 : e0_hi ≤ 33) :
    (100 + e0_hi ≤ 2 * (100 - e0_hi)) ∧ (4 * 2 ^ 4 < 5 * 13) :=
  ⟨by omega, by omega⟩

/-- SO(7) `n = 36` (`{6,7,8,9,10,11}`, deg 86) random-scan Glauber margin check:
    for `rho_lo >= 1248` (`/1000`) and `kap_hi <= 136` (`/10^6`) (both discharged in C04),
    `86 * kap_hi <= 11696`, `eta <= 95/10000`, and `rho_min * (1 - 2*eta - eta^2) > 1`
    (hence `C_coarse <= 1`). -/
theorem so7_n36_glauber_margin_cert (rho_lo kap_hi : Nat)
    (hrho : 1248 ≤ rho_lo) (hkap : kap_hi ≤ 136) :
    (86 * kap_hi ≤ 11696) ∧
    (86 * kap_hi * 10 ≤ 95 * rho_lo) ∧
    (rho_lo * (100000000 - 1900000 - 9025) > 1000 * 100000000) := by
  have h1 : 86 * kap_hi ≤ 11696 := by omega
  have h2 : 86 * kap_hi * 10 ≤ 95 * rho_lo := by omega
  have h3 : rho_lo * (100000000 - 1900000 - 9025) > 1000 * 100000000 := by omega
  exact ⟨h1, h2, h3⟩

/-- SO(7) two-scale prefactor & exponent check:
    Scale 1->0: `2 + 13 <= 16100`, `1232 * 13 <= 16100`;
    Scale 0->-1: `2 * 5 + 4 <= 5 * 630`, `4 * 784 <= 5 * 630`, `630 * 16100 < 11000000`;
    Bottom area `49 * 12 = 588`, small torus `121 * 12 = 1452`. -/
theorem so7_two_scale_prefactor_cert (b : Nat) :
    (2 + 13 ≤ 16100) ∧
    (1232 * 13 ≤ 16100) ∧
    (2 * 5 + 4 ≤ 5 * 630) ∧
    (4 * 784 ≤ 5 * 630) ∧
    (630 * 16100 < 11000000) ∧
    (49 * (12 * b) = 588 * b) ∧
    (121 * (12 * b) = 1452 * b) :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end YM2DSOOddAntiferro

