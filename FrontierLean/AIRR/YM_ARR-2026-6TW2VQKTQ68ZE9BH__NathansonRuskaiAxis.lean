/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6TW2VQKTQ68ZE9BH/
  Paper: Resolution of the Nathanson and Ruskai Axis-State Conjecture for Pauli Diagonal Channels Constant on Axes
  Source: papers/2026/12/6T/ARR-2026-6TW2VQKTQ68ZE9BH/src/lean/NathansonRuskaiAxis.lean (2026-12-17)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  NathansonRuskaiAxis.lean
  Standalone Init-only Lean 4.36.0 formalization of the universal all-dimension
  algebraic and rational inequalities supporting the resolution of the
  Nathanson and Ruskai (J. Phys. A 40 (2007), 8171-8204) axis-state conjecture
  and Theorem 27 (operator-norm optimality).
  Author: Lluis Eriksson
-/

namespace NathansonRuskaiAxis

/-- Constructive polynomial-identity tactic over `Int` using only `simp` and `omega`
    (axioms subset of `{propext, Quot.sound}`, never invoking `Classical.choice`). -/
private theorem mul_lit2 (x : Int) : x * 2 = x + x := by omega
private theorem mul_lit3 (x : Int) : x * 3 = x + x + x := by omega
private theorem mul_lit4 (x : Int) : x * 4 = x + x + x + x := by omega
private theorem mul_lit5 (x : Int) : x * 5 = x + x + x + x + x := by omega
private theorem mul_lit8 (x : Int) : x * 8 = x + x + x + x + x + x + x + x := by omega
private theorem lit2_mul (x : Int) : 2 * x = x + x := by omega
private theorem lit3_mul (x : Int) : 3 * x = x + x + x := by omega
private theorem lit4_mul (x : Int) : 4 * x = x + x + x + x := by omega
private theorem lit5_mul (x : Int) : 5 * x = x + x + x + x + x := by omega
private theorem lit8_mul (x : Int) : 8 * x = x + x + x + x + x + x + x + x := by omega

/-- Constructive polynomial-identity tactic over `Int` using only `simp` and `omega`
    (axioms subset of `{propext, Quot.sound}`, never invoking `Classical.choice`). -/
macro "int_poly" : tactic =>
  `(tactic| (
    simp only [
      mul_lit2, mul_lit3, mul_lit4, mul_lit5, mul_lit8,
      lit2_mul, lit3_mul, lit4_mul, lit5_mul, lit8_mul,
      Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add, Int.neg_sub,
      Int.sub_eq_add_neg, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
      Int.add_zero, Int.zero_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm
    ]
    try omega))

/-- Theorem 1(c) positive-dominant L2 monotonicity lemma (fixing Nathanson and Ruskai Appendix A.2):
    For every d >= 2 and integers N > M with d * M >= D (encoding y_0 = N/D > y_ax = M/D >= 1/d),
    the cleared-denominator Frobenius-squared lower bound (d - 1) * N^2 + (D - N)^2 is strictly larger
    at N than at M. -/
theorem thm1b_quad_mono (d N M D : Int)
    (hd : 2 <= d) (hNM : M < N) (hM : D <= d * M) :
    (d - 1) * M * M + (D - M) * (D - M) < (d - 1) * N * N + (D - N) * (D - N) := by
  have h1 : (d - 1) * N * N + (D - N) * (D - N) - ((d - 1) * M * M + (D - M) * (D - M))
      = (N - M) * (d * (N + M) - 2 * D) := by int_poly
  have hpos1 : 0 < N - M := by omega
  have hN_gt : d * M < d * N := Int.mul_lt_mul_of_pos_left hNM (by omega)
  have hpos2 : 0 < d * (N + M) - 2 * D := by
    have hmul : d * (N + M) = d * N + d * M := Int.mul_add d N M
    omega
  have hprod : 0 < (N - M) * (d * (N + M) - 2 * D) := Int.mul_pos hpos1 hpos2
  omega

/-- Helper: for d >= 3, d^2 - d - 1 >= 5. -/
theorem thm1c_rat_denom_pos (d : Int) (hd : 3 <= d) :
    5 <= d * d - d - 1 := by
  have h : 0 <= (d - 3) * (d + 2) := Int.mul_nonneg (by omega) (by omega)
  have e : (d - 3) * (d + 2) = d * d - d - 6 := by int_poly
  omega

/-- Theorem 1(c) CPTP lower boundary for the rational one-symmetry-axis family Phi^{rat}_d:
    With a_d = -1/(d^2-d-1) and b_d = 1/((d-1)(d^2-d-1)), clearing (d-1)(d^2-d-1) gives
    b_d + d * a_d = -1/(d-1) identically for all d. -/
theorem thm1c_rat_cptp_lower (d : Int) :
    1 + d * (-(d - 1)) = -(d * d - d - 1) := by
  int_poly

/-- Theorem 1(c) CPTP upper condition for Phi^{rat}_d:
    -(1/(d-1)) <= 1 + d * a_d, i.e., -(d^2-d-1) <= (d-1)*(d^2 - 2d - 1) for all d >= 3. -/
theorem thm1c_rat_cptp_upper (d : Int) (hd : 3 <= d) :
    -(d * d - d - 1) <= (d - 1) * (d * d - 2 * d - 1) := by
  have hsq : 0 <= d * d := Int.mul_nonneg (by omega) (by omega)
  have h1 : 0 <= (d - 3) * (d * d) := Int.mul_nonneg (by omega) hsq
  have e : (d - 1) * (d * d - 2 * d - 1) + (d * d - d - 1)
      = (d - 3) * (d * d) + d * d := by int_poly
  omega

/-- Theorem 1(c) exact axis-state tie for Phi^{rat}_d:
    Both axis-1 top eigenvalue (1 + (d-1)*b_d)/d and axis-2 top eigenvalue (1 - a_d)/d
    equal (d - 1)/(d^2 - d - 1) for all d. -/
theorem thm1c_rat_axis_tie (d : Int) :
    (d * d - d - 1) + 1 = d * (d - 1) := by
  int_poly

/-- Theorem 1(c) strict positivity of all three distinct eigenvalues of Phi^{rat}_d(|w><w|) for d >= 3. -/
theorem thm1c_rat_eigenvalues_pos (d : Int) (hd : 3 <= d) :
    0 < d * (d * d - 3 * d + 3) ∧
    0 < d * (d - 2) ∧
    0 < d * d * d - 4 * d * d + 5 * d - 1 := by
  have h1 : 0 <= (d - 3) * d := Int.mul_nonneg (by omega) (by omega)
  have e1 : (d - 3) * d + 3 = d * d - 3 * d + 3 := by int_poly
  have hp1 : 0 < d * (d * d - 3 * d + 3) := Int.mul_pos (by omega) (by omega)
  have hp2 : 0 < d * (d - 2) := Int.mul_pos (by omega) (by omega)
  have h3 : 0 <= d * ((d - 2) * (d - 2)) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have e3 : d * ((d - 2) * (d - 2)) + (d - 1) = d * d * d - 4 * d * d + 5 * d - 1 := by int_poly
  exact ⟨hp1, hp2, by omega⟩

/-- Theorem 1(c) exact trace identity for Phi^{rat}_d(|w><w|) across all d:
    (d - 2) * lam_perp + m00 + m11 = 1 after clearing denominator (d-1)^2 * (d^2 - d - 1). -/
theorem thm1c_rat_trace_one (d : Int) :
    (d - 2) * (d * (d * d - 3 * d + 3))
    + (d - 1) * (d * (d - 2))
    + (d * d * d - 4 * d * d + 5 * d - 1)
    = (d - 1) * (d - 1) * (d * d - d - 1) := by
  int_poly

/-- Theorem 1(c) dominance of lam_perp over m00 and m11 for all d >= 3:
    lam_perp - m00 = d / ((d-1)^2 (d^2-d-1)) > 0 and lam_perp - m11 = (d-1)^2 / ((d-1)^2 (d^2-d-1)) > 0. -/
theorem thm1c_rat_dominates_m00_m11 (d : Int) (hd : 3 <= d) :
    (d - 1) * (d * (d - 2)) < d * (d * d - 3 * d + 3) ∧
    d * d * d - 4 * d * d + 5 * d - 1 < d * (d * d - 3 * d + 3) := by
  have e1 : d * (d * d - 3 * d + 3) - (d - 1) * (d * (d - 2)) = d := by int_poly
  have e2 : d * (d * d - 3 * d + 3) - (d * d * d - 4 * d * d + 5 * d - 1) = (d - 1) * (d - 1) := by int_poly
  have hsq : 0 < (d - 1) * (d - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨by omega, by omega⟩

/-- Theorem 1(c) exact strict operator-norm violation gap for Phi^{rat}_d across ALL d >= 3:
    lam_perp - ax = 1 / ((d-1)^2 (d^2-d-1)) > 0 (cleared-denominator exact identity). -/
theorem thm1c_rat_strict_gap (d : Int) :
    d * (d * d - 3 * d + 3) - (d - 1) * (d - 1) * (d - 1) = 1 := by
  int_poly

/-- Theorem 1(c) extreme-boundary two-negative-axis channel Phi_{d-1}:
    With (d-1) axes at 1/(d-1)^2 and 2 axes at -1/(d-1), exact CPTP boundary equality holds
    and all axis states tie at operator norm 1/(d-1). -/
theorem thm1c_bdry_cptp (d : Int) :
    (d - 1) * 1 + 2 * (-(d - 1)) = -(d - 1) ∧
    (d - 1) * 1 + d * (-1) = -1 := by
  exact ⟨by omega, by omega⟩

/-- Theorem 2 first-derivative cancellation at theta_0 = arccos(1/sqrt(d)):
    mu_2'(theta_0) + (d - 2) * lam_perp'(theta_0) = 0 identically. -/
theorem thm2_first_deriv_cancel (d a b : Int) :
    2 * (a - b) * (d - 2) + (d - 2) * (-2 * (a - b)) = 0 := by
  int_poly

/-- Theorem 2 lower-right norm identity:
    (d - 2)^2 + (d - 2) = (d - 2) * (d - 1) identically. -/
theorem thm2_lower_right_norm (d : Int) :
    (d - 2) * (d - 2) + (d - 2) = (d - 2) * (d - 1) := by
  int_poly

/-- Theorem 2 Master Hessian Algebraic Identity (universally quantified over all d, a, b, f1, f2):
    8*(b-a)*(a*(d-1)+b)*f1 + 4*(d-2)*(b-a)^2*f2
    = 4*d*(b^2-a^2)*f1 + 4*(d-2)*(b-a)^2*(f2-f1). -/
theorem thm2_master_hessian_identity (d a b f1 f2 : Int) :
    8 * (b - a) * (a * (d - 1) + b) * f1 + 4 * (d - 2) * ((b - a) * (b - a)) * f2
    = 4 * d * (b * b - a * a) * f1 + 4 * (d - 2) * ((b - a) * (b - a)) * (f2 - f1) := by
  int_poly

/-- Theorem 3 diagonal state |w> exact L2-conservation identity across all d:
    (d - 1)^2 + (d^2 - 2d - 1)^2 + (d - 2)*(d + 1)^2 = d*(d - 1)^3. -/
theorem thm3_diagonal_w_norm_sq (d : Int) :
    (d - 1) * (d - 1)
    + (d * d - 2 * d - 1) * (d * d - 2 * d - 1)
    + (d - 2) * ((d + 1) * (d + 1))
    = d * ((d - 1) * (d - 1) * (d - 1)) := by
  int_poly

/-- Theorem 3 diagonal state |w> exact cubic gap coefficient:
    After clearing 6 * d^3 * (d-1)^3, the O(eps^3) coefficient of
    Tr f(Phi_{a, b_*(eps)}(|w><w|)) - g(a) equals 4 * d^2 * (d - 1) * (d - 2) * f3,
    which is strictly positive for all d >= 3 and f3 > 0. -/
theorem thm3_diagonal_w_cubic_gap (d : Int) :
    -((d - 1) * (d - 1) * (d - 1))
    - (d * d - 2 * d - 1) * (d * d - 2 * d - 1) * (d * d - 2 * d - 1)
    + (d - 2) * ((d + 1) * (d + 1) * (d + 1))
    + d * ((d - 1) * (d - 1) * (d - 1) * (d - 1)) * (d - 2)
    - 2 * d * ((d - 1) * (d - 1)) * (d - 2)
    = 4 * (d * d) * (d - 1) * (d - 2) := by
  int_poly

/-- Theorem 4(b) exact corner certificate and derivative bridge for composite d = a*b (a, b >= 2):
    2^12 = 4096 > 3125 = 5^5 (certifying F(2,2) = ln(4096/3125) > 0), and
    for all b >= 2, 2*b > b + 1 (certifying 2/(b+1) > 1/b, hence dF/db > 0 for all a, b >= 2). -/
theorem thm4b_corner_and_deriv_bridge (a b : Int) (ha : 2 <= a) (hb : 2 <= b) :
    5 ^ 5 < 2 ^ 12 ∧ b + 1 < 2 * b ∧ 2 * b <= a * b := by
  refine ⟨by decide, by omega, ?_⟩
  exact Int.mul_le_mul_of_nonneg_right ha (by omega)

/-- Theorem 3 Master Hessian leading-coefficient positivity:
    (-8) + 24 = 16 > 0 (so -8/3 + 8 = 16/3 > 0) and (d - 2) > 0 for all d >= 3. -/
theorem thm3_hessian_coeff_pos (d : Int) (hd : 3 <= d) :
    0 < 16 * (d - 2) := by
  omega

end NathansonRuskaiAxis
