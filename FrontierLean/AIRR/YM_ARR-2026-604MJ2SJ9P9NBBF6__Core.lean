/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-604MJ2SJ9P9NBBF6/
  Paper: Disproof of the Allen-Meyer Achievable-Negativity Conjecture in All Dimensions D >= 3 and Exact Asymptotics of Generalized-W Monogamy
  Source: papers/2026/12/60/ARR-2026-604MJ2SJ9P9NBBF6/src/lean/Core.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Algebraic Core Formalization for the Resolution of the Allen-Meyer Conjectures

Pure `Init`-only Lean 4.36.0 formalization (`-DwarningAsError=true`, no `sorry`,
no `admit`, no `native_decide`, standard axioms strictly a subset of
`{propext, Quot.sound}` — verified by `AuditAxioms.lean`).

All theorems are proved over `Int` (representing cleared-denominator rational/real
identities and universal polynomial inequalities across all dimensions `D >= 2`).
-/

namespace AllenMeyerNegativity

-- Helper tactic expanding integer polynomial expressions constructively (no Classical.choice).
set_option linter.unusedSimpArgs false in
private theorem zpoly_expand_helper {a b : Int} (h : a = b) : a = b := h

local macro "zring" : tactic => `(tactic| (
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.neg_add, Int.neg_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.reduceMul, Int.mul_one, Int.one_mul]
  try simp only [← Int.mul_assoc]
  try omega))

set_option linter.unusedSimpArgs false in
private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg h' h'
    simpa [Int.neg_mul_neg] using hmul

private theorem sq_pos_of_ne_zero {a : Int} (ha : a ≠ 0) : 0 < a * a := by
  rcases Int.lt_trichotomy a 0 with h | h | h
  · have h' : 0 < -a := Int.neg_pos_of_neg h
    have hmul : 0 < (-a) * (-a) := Int.mul_pos h' h'
    simpa [Int.neg_mul_neg] using hmul
  · exact absurd h ha
  · exact Int.mul_pos h h

set_option linter.unusedSimpArgs false in
/-- **Theorem 1(a) — Diagonal Dominance Identity (Upper Branch).**
For `s = x + y + c2`, the directional derivative of the `3 x 3` block cubic `q` along
`(-d/dx - d/dy)` equals `d2 * c2 + (d2 - x - y) * mu`. -/
theorem thm1a_diagonal_dominance_eq (x y c2 d2 mu : Int) :
    -((y - d2) * mu - d2 * ((x + y + c2) - y)) - x * (mu + d2)
      = d2 * c2 + (d2 - x - y) * mu := by
  zring

/-- Strict positivity of the diagonal-dominance identity on the upper branch `d2 >= x + y + c2`
whenever `d2 > 0`, `c2 > 0`, `mu >= 0`. -/
theorem thm1a_diagonal_dominance_pos (x y c2 d2 mu : Int)
    (hd : 0 < d2) (hc : 0 < c2) (hmu : 0 ≤ mu) (hup : x + y + c2 ≤ d2) :
    0 < -((y - d2) * mu - d2 * ((x + y + c2) - y)) - x * (mu + d2) := by
  rw [thm1a_diagonal_dominance_eq]
  have h1 : 0 < d2 * c2 := Int.mul_pos hd hc
  have h2 : 0 ≤ d2 - x - y := by omega
  have h3 : 0 ≤ (d2 - x - y) * mu := Int.mul_nonneg h2 hmu
  omega

set_option linter.unusedSimpArgs false in
/-- **Theorem 1(a) — Exact Cubic Remainder Identity.**
Relates the `3 x 3` block cubic `q(mu)` to the `c = 0` quadratic `mu^2 + y*mu - (x + c2)*d2`. -/
theorem thm1a_cubic_shift_eq (x y c2 d2 mu : Int) :
    mu * mu * mu + (x + y + c2) * mu * mu + x * (y - d2) * mu - x * d2 * (x + c2)
      = (mu + x + c2) * (mu * mu + y * mu - (x + c2) * d2)
        + c2 * (mu * (d2 - y) + (x + c2) * d2) := by
  zring

set_option linter.unusedSimpArgs false in
/-- **Theorem 1(b) — Division-Free Lower-Branch Exact Positive Polynomial (SOS) Identity.**
Homogenized over `Int` with `S = x + y + z`, `W = (2*x + z)*u`, and `0 <= u <= U`
(representing `u / U in [0, 1]` and `w / S = ((2*x + z)/(2*S)) * (u / U)`). -/
theorem thm1b_lower_branch_homog_eq (x y z u U : Int) :
    U * (((2 * x + z) * u) * ((2 * x + z) * u) * ((2 * x + z) * u))
      + 2 * U * U * (x + y + z) * (((2 * x + z) * u) * ((2 * x + z) * u))
      + 4 * U * x * (y * U * U - u * u * (x + y + z)) * ((2 * x + z) * u)
      - 8 * U * U * u * u * x * (x + z) * (x + y + z)
      = 2 * U * U * u * u * z * z * (x + y + z)
        + U * u * u * u * z * z * (2 * x + z)
        + 4 * U * u * (U * U - u * u) * x * y * (2 * x + z) := by
  zring

set_option linter.unusedSimpArgs false in
/-- Nonnegativity of the lower-branch cleared cubic whenever `x, y, z >= 0` and `0 <= u <= U`. -/
theorem thm1b_lower_branch_homog_nonneg (x y z u U : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 ≤ u) (huU : u ≤ U) :
    0 ≤ U * (((2 * x + z) * u) * ((2 * x + z) * u) * ((2 * x + z) * u))
        + 2 * U * U * (x + y + z) * (((2 * x + z) * u) * ((2 * x + z) * u))
        + 4 * U * x * (y * U * U - u * u * (x + y + z)) * ((2 * x + z) * u)
        - 8 * U * U * u * u * x * (x + z) * (x + y + z) := by
  rw [thm1b_lower_branch_homog_eq]
  have hU : 0 ≤ U := Int.le_trans hu huU
  have hS : 0 ≤ x + y + z := by omega
  have h2xz : 0 ≤ 2 * x + z := by omega
  have hU2u2 : 0 ≤ U * U - u * u := by
    have hdiff : U * U - u * u = (U - u) * (U + u) := by zring
    rw [hdiff]
    exact Int.mul_nonneg (by omega) (by omega)
  have t1 : 0 ≤ 2 * U * U * u * u * z * z * (x + y + z) := by
    have a : 0 ≤ 2 * (U * U) := Int.mul_nonneg (by decide) (sq_nonneg U)
    have b : 0 ≤ (u * u) * (z * z) := Int.mul_nonneg (sq_nonneg u) (sq_nonneg z)
    have c : 0 ≤ (2 * (U * U)) * ((u * u) * (z * z)) * (x + y + z) :=
      Int.mul_nonneg (Int.mul_nonneg a b) hS
    have eq1 : 2 * U * U * u * u * z * z * (x + y + z) = (2 * (U * U)) * ((u * u) * (z * z)) * (x + y + z) := by zring
    rw [eq1]; exact c
  have t2 : 0 ≤ U * u * u * u * z * z * (2 * x + z) := by
    have a : 0 ≤ U * u := Int.mul_nonneg hU hu
    have b : 0 ≤ (u * u) * (z * z) := Int.mul_nonneg (sq_nonneg u) (sq_nonneg z)
    have c : 0 ≤ (U * u) * ((u * u) * (z * z)) * (2 * x + z) :=
      Int.mul_nonneg (Int.mul_nonneg a b) h2xz
    have eq2 : U * u * u * u * z * z * (2 * x + z) = (U * u) * ((u * u) * (z * z)) * (2 * x + z) := by zring
    rw [eq2]; exact c
  have t3 : 0 ≤ 4 * U * u * (U * U - u * u) * x * y * (2 * x + z) := by
    have a : 0 ≤ 4 * (U * u) := Int.mul_nonneg (by decide) (Int.mul_nonneg hU hu)
    have b : 0 ≤ (U * U - u * u) * (x * y) := Int.mul_nonneg hU2u2 (Int.mul_nonneg hx hy)
    have c : 0 ≤ (4 * (U * u)) * ((U * U - u * u) * (x * y)) * (2 * x + z) :=
      Int.mul_nonneg (Int.mul_nonneg a b) h2xz
    have eq3 : 4 * U * u * (U * U - u * u) * x * y * (2 * x + z) =
        (4 * (U * u)) * ((U * U - u * u) * (x * y)) * (2 * x + z) := by zring
    rw [eq3]; exact c
  omega

set_option linter.unusedSimpArgs false in
/-- **Theorem 1(b) — Upper-vs-Lower Branch Comparison Identity.**
With `S = f + g`, `(f*s + 2*g*r)^2 - (f^2*s^2 + 4*g*S*r^2) = 4*f*g*r*(s - r)`. -/
theorem thm1b_branch_comparison_eq (f g s r : Int) :
    (f * s + 2 * g * r) * (f * s + 2 * g * r) - (f * f * s * s + 4 * g * (f + g) * r * r)
      = 4 * f * g * r * (s - r) := by
  zring

set_option linter.unusedSimpArgs false in
/-- Upper branch (`r >= s`, i.e., `d >= sqrt(s)`) yields `psi >= 0`. -/
theorem thm1b_upper_branch_nonpos_diff (f g s r : Int)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hr : 0 ≤ r) (hup : s ≤ r) :
    (f * s + 2 * g * r) * (f * s + 2 * g * r) ≤ f * f * s * s + 4 * g * (f + g) * r * r := by
  have heq := thm1b_branch_comparison_eq f g s r
  have h1 : 0 ≤ 4 * f * g * r := by
    have a : 0 ≤ 4 * f := Int.mul_nonneg (by decide) hf
    have b : 0 ≤ g * r := Int.mul_nonneg hg hr
    have eq1 : 4 * f * g * r = (4 * f) * (g * r) := by zring
    rw [eq1]; exact Int.mul_nonneg a b
  have h2 : 0 ≤ r - s := by omega
  have h3 : 0 ≤ (4 * f * g * r) * (r - s) := Int.mul_nonneg h1 h2
  have h4 : 4 * f * g * r * (s - r) = -((4 * f * g * r) * (r - s)) := by zring
  omega

set_option linter.unusedSimpArgs false in
/-- **Theorem 4(b) — Algebraic Core of the Minkowski / Cauchy-Schwarz Inequality.** -/
theorem thm4b_minkowski_core (a1 b1 a2 b2 : Int) :
    (a1 * a2 + b1 * b2) * (a1 * a2 + b1 * b2)
      ≤ (a1 * a1 + b1 * b1) * (a2 * a2 + b2 * b2) := by
  have hid : (a1 * a1 + b1 * b1) * (a2 * a2 + b2 * b2) - (a1 * a2 + b1 * b2) * (a1 * a2 + b1 * b2)
      = (a1 * b2 - a2 * b1) * (a1 * b2 - a2 * b1) := by zring
  have hsq := sq_nonneg (a1 * b2 - a2 * b1)
  omega

set_option linter.unusedSimpArgs false in
/-- **Theorem 4(c), Part (i) — All-`D >= 2` Quadratic Strict Positivity for `N_{AB} + N_{AC} < D - 7/8`.**
For `A = D*(D-1)^2*(D+2)`, `B4 = -(D-1)*(8*D^2 + D - 11)`, `C64 = (8*D - 7)^2`,
we have `64 * A * (64*A*s^2 + 16*B4*s*q + C64*q^2) = (64*A*s + 8*B4*q)^2 + 64*(D-1)^2*(120*D - 121)*q^2`. -/
theorem thm4c_quadratic_completed_square (D s q : Int) :
    64 * (D * (D - 1) * (D - 1) * (D + 2)) *
      (64 * (D * (D - 1) * (D - 1) * (D + 2)) * s * s
       + 16 * (-(D - 1) * (8 * D * D + D - 11)) * s * q
       + ((8 * D - 7) * (8 * D - 7)) * q * q)
      = (64 * (D * (D - 1) * (D - 1) * (D + 2)) * s + 8 * (-(D - 1) * (8 * D * D + D - 11)) * q)
        * (64 * (D * (D - 1) * (D - 1) * (D + 2)) * s + 8 * (-(D - 1) * (8 * D * D + D - 11)) * q)
        + 64 * (D - 1) * (D - 1) * (120 * D - 121) * q * q := by
  have hdisc : (D * (D - 1) * (D - 1) * (D + 2)) * ((8 * D - 7) * (8 * D - 7))
      - (-(D - 1) * (8 * D * D + D - 11)) * (-(D - 1) * (8 * D * D + D - 11))
      = (D - 1) * (D - 1) * (120 * D - 121) := by zring
  have hstep : ∀ A B4 C64 : Int,
      64 * A * (64 * A * s * s + 16 * B4 * s * q + C64 * q * q)
      = (64 * A * s + 8 * B4 * q) * (64 * A * s + 8 * B4 * q) + 64 * (A * C64 - B4 * B4) * q * q := by
    intro A B4 C64; zring
  rw [hstep, hdisc]
  simp only [Int.mul_assoc]

set_option linter.unusedSimpArgs false in
theorem thm4c_quadratic_pos_all_D (D s q : Int) (hD : 2 ≤ D) (hq : q ≠ 0) :
    0 < 64 * (D * (D - 1) * (D - 1) * (D + 2)) * s * s
        + 16 * (-(D - 1) * (8 * D * D + D - 11)) * s * q
        + ((8 * D - 7) * (8 * D - 7)) * q * q := by
  let A := D * (D - 1) * (D - 1) * (D + 2)
  let B4 := -(D - 1) * (8 * D * D + D - 11)
  let C64 := (8 * D - 7) * (8 * D - 7)
  have hA : 0 < A := by
    have h1 : 0 < D := by omega
    have h2 : 0 < D - 1 := by omega
    have h3 : 0 < D + 2 := by omega
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos h1 h2) h2) h3
  have h64A : 0 < 64 * A := Int.mul_pos (by decide) hA
  have hrem_pos : 0 < 64 * (D - 1) * (D - 1) * (120 * D - 121) * q * q := by
    have h1 : 0 < 64 * (D - 1) := Int.mul_pos (by decide) (by omega)
    have h2 : 0 < (64 * (D - 1)) * (D - 1) := Int.mul_pos h1 (by omega)
    have h3 : 0 < 120 * D - 121 := by omega
    have h4 : 0 < ((64 * (D - 1)) * (D - 1)) * (120 * D - 121) := Int.mul_pos h2 h3
    have h5 : 0 < q * q := sq_pos_of_ne_zero hq
    have h6 : 0 < (((64 * (D - 1)) * (D - 1)) * (120 * D - 121)) * (q * q) := Int.mul_pos h4 h5
    have eqr : 64 * (D - 1) * (D - 1) * (120 * D - 121) * q * q
        = (((64 * (D - 1)) * (D - 1)) * (120 * D - 121)) * (q * q) := by zring
    rw [eqr]; exact h6
  have hcs := thm4c_quadratic_completed_square D s q
  have hsq := sq_nonneg (64 * (D * (D - 1) * (D - 1) * (D + 2)) * s + 8 * (-(D - 1) * (8 * D * D + D - 11)) * q)
  have hprod_pos : 0 < 64 * A * (64 * A * s * s + 16 * B4 * s * q + C64 * q * q) := by
    dsimp only [A, B4, C64]
    omega
  by_cases hpos : 0 < 64 * A * s * s + 16 * B4 * s * q + C64 * q * q
  · exact hpos
  · have hneg : 0 ≤ -(64 * A * s * s + 16 * B4 * s * q + C64 * q * q) := by omega
    have hm : 0 ≤ (64 * A) * (-(64 * A * s * s + 16 * B4 * s * q + C64 * q * q)) :=
      Int.mul_nonneg (by omega) hneg
    have eqm : (64 * A) * (-(64 * A * s * s + 16 * B4 * s * q + C64 * q * q))
        = -(64 * A * (64 * A * s * s + 16 * B4 * s * q + C64 * q * q)) := by
      simp only [Int.mul_neg]
    omega

set_option linter.unusedSimpArgs false in
/-- **Theorem 4(c), Part (ii) — Exact 3-Square SOS Certificate for `P_64(u) > 0`.**
Homogenized over all rational `u / q` (`q != 0`), proves
`561*(561*u^4 - 800*u^3*q + 544*u^2*q^2 - 512*u*q^3 + 256*q^4) > 0`. -/
theorem thm4c_quartic_sos_eq (u q : Int) :
    561 * (561 * u * u * u * u - 800 * u * u * u * q + 544 * u * u * q * q
           - 512 * u * q * q * q + 256 * q * q * q * q)
      = (561 * u * u - 400 * u * q) * (561 * u * u - 400 * u * q)
        + 143616 * (q * q) * ((u - q) * (u - q))
        + 1568 * (u * u) * (q * q) := by
  zring

theorem thm4c_quartic_pos_all_Q (u q : Int) (hq : q ≠ 0) :
    0 < 561 * u * u * u * u - 800 * u * u * u * q + 544 * u * u * q * q
        - 512 * u * q * q * q + 256 * q * q * q * q := by
  have heq := thm4c_quartic_sos_eq u q
  have hq2 : 0 < q * q := sq_pos_of_ne_zero hq
  have hs1 : 0 ≤ (561 * u * u - 400 * u * q) * (561 * u * u - 400 * u * q) := sq_nonneg _
  have hs2 : 0 ≤ 143616 * (q * q) * ((u - q) * (u - q)) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (sq_nonneg (u - q))
  have hs3 : 0 ≤ 1568 * (u * u) * (q * q) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (sq_nonneg u)) (by omega)
  have hstrict : 0 < 143616 * (q * q) * ((u - q) * (u - q)) + 1568 * (u * u) * (q * q) := by
    by_cases hu : u = 0
    · subst hu
      have h1 : 0 < 143616 * (q * q) := Int.mul_pos (by decide) hq2
      have h2 : 0 < (0 - q) * (0 - q) := sq_pos_of_ne_zero (by omega)
      have hpos : 0 < 143616 * (q * q) * ((0 - q) * (0 - q)) := Int.mul_pos h1 h2
      omega
    · have hu2 : 0 < u * u := sq_pos_of_ne_zero hu
      have hpos : 0 < 1568 * (u * u) * (q * q) :=
        Int.mul_pos (Int.mul_pos (by decide) hu2) hq2
      omega
  omega

set_option linter.unusedSimpArgs false in
/-- **Theorem 5 — Exact Eigenvalue Product Identity `lam_+ * lam_- = -q * F <= 0`.**
Cleared by `S`, with `(D^2 - 1) * q = S - F`, proves the `2 x 2` block determinant
is identically `-4 * D^2 * q * F <= 0` for all `D >= 2` and `0 <= F <= S`. -/
theorem thm5_isotropic_det_eq (D F q S : Int) (hq : (D * D - 1) * q = S - F) :
    (S - D * D * q) * (S - D * D * q)
      - (S * S + 2 * D * D * S * q - D * D * (3 * D * D - 4) * q * q)
      = -4 * D * D * q * F := by
  have hF : F = S - (D * D - 1) * q := by omega
  rw [hF]
  zring

/-- **Theorem 5 — Exact Algebraic Separation Certificates.**
1. At `D = 2`, `(3*sqrt(3) - 1)/4 > (8*sqrt(2) - 4)/7` reduces to `644^2 < 378^2 * 3`.
2. As `D -> infty`, `2/sqrt(3) - 1 > 1/8` reduces to `9^2 * 3 < 16^2`. -/
theorem thm5_d2_beats_am2_cert : 644 * 644 < 378 * 378 * 3 := by decide

theorem thm5_asymptotic_beats_genW_cert : 9 * 9 * 3 < 16 * 16 := by decide

set_option linter.unusedSimpArgs false in
/-- **Theorem 5(c) — Exact Universal `F = 2/3` Exceeding `D - 7/8` for All `D >= 11`.**
Clearing denominators `576*(D^2 - 1)^2`, `rad - lin^2 > 0` reduces to
`64*(12*D^4 - 20*D^2 + 9) - (27*D^2 + 8*D - 27)^2 = 3*(D^2 - 1)*(13*D^2 - 144*D + 51)`. -/
theorem thm5_f23_rad_minus_lin_sq_eq (D : Int) :
    64 * (12 * D * D * D * D - 20 * D * D + 9)
      - (27 * D * D + 8 * D - 27) * (27 * D * D + 8 * D - 27)
      = 3 * (D * D - 1) * (13 * D * D - 144 * D + 51) := by
  zring

set_option linter.unusedSimpArgs false in
theorem thm5_f23_beats_genW_all_D11 (D : Int) (hD : 11 ≤ D) :
    0 < 64 * (12 * D * D * D * D - 20 * D * D + 9)
        - (27 * D * D + 8 * D - 27) * (27 * D * D + 8 * D - 27) := by
  rw [thm5_f23_rad_minus_lin_sq_eq]
  have h1 : 0 < D * D - 1 := by
    have : (D - 1) * (D + 1) = D * D - 1 := by zring
    have hpos : 0 < (D - 1) * (D + 1) := Int.mul_pos (by omega) (by omega)
    omega
  have h2 : 0 < 13 * D * D - 144 * D + 51 := by
    have hsq : 13 * D * D - 144 * D + 51
        = 13 * ((D - 11) * (D - 11)) + 142 * (D - 11) + 40 := by zring
    have hs : 0 ≤ (D - 11) * (D - 11) := sq_nonneg (D - 11)
    omega
  exact Int.mul_pos (Int.mul_pos (by decide) h1) h2


set_option linter.unusedSimpArgs false in
/-- **Theorem 1 — Stationary-Point Polynomial Identity.**
Squaring `(D - 2)*sqrt(s*(1 - (D - 1)*s)) = 2*(D - 1)*s - 1` yields
`(2*(D - 1)*s - 1)^2 - (D - 2)^2*s*(1 - (D - 1)*s) = (1 - D*s)*(1 - D*(D - 1)*s)`
(homogenized with denominator `q`). -/
theorem thm1_stationary_poly_eq (D s q : Int) :
    (2 * (D - 1) * s - q) * (2 * (D - 1) * s - q)
      - (D - 2) * (D - 2) * s * (q - (D - 1) * s)
      = (q - D * s) * (q - D * (D - 1) * s) := by
  zring

set_option linter.unusedSimpArgs false in
/-- **Theorem 4(c) — Exact Concavity Radicand Certificate (`48 d^4 t^4`).** -/
theorem thm4c_phi1_concavity_cert_eq (d t : Int) :
    (64 * d * d * d * d + 16 * d * d * t * t + t * t * t * t)
      * (64 * d * d * d * d + 16 * d * d * t * t + t * t * t * t)
      - (12 * d * d + t * t) * (12 * d * d + t * t) * t * t * (t * t + 8 * d * d)
      = 4096 * d * d * d * d * d * d * d * d
        + 896 * d * d * d * d * d * d * t * t
        + 48 * d * d * d * d * t * t * t * t := by
  zring

/-- **Theorem 5(c) — Integer Core of All-`D >= 2` Denominator Separation.**
Since `4*D*(D+2) > (2*D+1)^2` for `D >= 1`, `sqrt(D*(D+2)) > D + 1/2`, and
`11^2 = 121 > 108 = 36*3` yields `2*(5 - 2*sqrt(3)) > 2*sqrt(3) - 1`. -/
theorem thm5_allD_sqrt_lower_sq (D : Int) (hD : 2 ≤ D) :
    (2 * D + 1) * (2 * D + 1) < 4 * D * (D + 2) := by
  have heq : 4 * D * (D + 2) - (2 * D + 1) * (2 * D + 1) = 4 * D - 1 := by zring
  omega

theorem thm5_allD_denom_const_cert : 36 * 3 < 11 * 11 := by decide

end AllenMeyerNegativity
