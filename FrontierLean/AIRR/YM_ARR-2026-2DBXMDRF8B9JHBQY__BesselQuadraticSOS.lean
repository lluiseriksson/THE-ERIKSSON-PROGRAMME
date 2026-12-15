/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2DBXMDRF8B9JHBQY/
  Paper: Exact Leading Non-Gaussian Cumulants, Verblunsky Susceptibility Ceilings, and Imaginary-Axis Positivity for Classical-Group Single-Plaquette Wilson Measures
  Source: papers/2026/12/2D/ARR-2026-2DBXMDRF8B9JHBQY/src/lean/ClassicalGroupPositivity/BesselQuadraticSOS.lean (2026-12-15)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace ClassicalGroupPositivity

/-- Helper: square of any integer is nonnegative (constructive, zero Classical.choice). -/
theorem sq_nonneg_int (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -t := by omega
    have heq : t * t = (-t) * (-t) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg hneg hneg

/-- Helper: square of a nonzero integer is strictly positive (constructive). -/
theorem sq_pos_of_ne_zero (t : Int) (ht : t ≠ 0) : 0 < t * t := by
  by_cases h : 0 < t
  · exact Int.mul_pos h h
  · have hneg : 0 < -t := by omega
    have heq : t * t = (-t) * (-t) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_pos hneg hneg

/-- Exact SOS decomposition for the SO(4) imaginary-axis Bessel quadratic form
    2*x^2 * (2*a^2 - (2/x)*a*b + 2*b^2) = (2*x*a - b)^2 + (4*x^2 - 1)*b^2. -/
theorem so4_quadratic_sos (x a b : Int) :
    4 * (x * x) * (a * a) - 4 * x * a * b + 4 * (x * x) * (b * b) =
      (2 * x * a - b) * (2 * x * a - b) + (4 * (x * x) - 1) * (b * b) := by
  have h1 : (2 * x * a - b) * (2 * x * a - b) =
      4 * (x * x) * (a * a) - 4 * x * a * b + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : (2 * x * a) * (2 * x * a) = 4 * (x * x) * (a * a) := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have hc : b * (2 * x * a) = 2 * x * a * b := by ac_rfl
    have h4xab : 4 * x * a * b = 2 * x * a * b + 2 * x * a * b := by
      have : (4 : Int) = 2 + 2 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [ha, hc, h4xab]
    omega
  have h2 : (4 * (x * x) - 1) * (b * b) = 4 * (x * x) * (b * b) - b * b := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h1, h2]
  omega

/-- Strict positivity of the SO(4) quadratic form whenever 4*x^2 > 1 and (a, b) != (0, 0). -/
theorem so4_quadratic_pos (x a b : Int) (hx : 1 < 4 * (x * x)) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < 4 * (x * x) * (a * a) - 4 * x * a * b + 4 * (x * x) * (b * b) := by
  rw [so4_quadratic_sos]
  have hsq1 : 0 ≤ (2 * x * a - b) * (2 * x * a - b) := sq_nonneg_int _
  have hdisc : 0 < 4 * (x * x) - 1 := by omega
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by
      cases hab with
      | inl h => exact h
      | inr h => exact absurd rfl h
    have hxne : x ≠ 0 := by
      intro hx0
      subst hx0
      omega
    have h2xa : 2 * x * a - 0 ≠ 0 := by
      intro h0
      have hprod : (2 * x) * a = 0 := by omega
      rcases Int.mul_eq_zero.mp hprod with h2x | ha0
      · omega
      · exact ha ha0
    have hpos := sq_pos_of_ne_zero _ h2xa
    simp only [Int.mul_zero, Int.add_zero]
    exact hpos
  · have hb2 : 0 < b * b := sq_pos_of_ne_zero b hb
    have hterm2 : 0 < (4 * (x * x) - 1) * (b * b) := Int.mul_pos hdisc hb2
    omega

/-- Exact SOS decomposition for the Sp(2) imaginary-axis Bessel quadratic form
    4*x^2 * (a^2 - (3/x)*a*b + b^2) = (2*x*a - 3*b)^2 + (4*x^2 - 9)*b^2. -/
theorem sp2_quadratic_sos (x a b : Int) :
    4 * (x * x) * (a * a) - 12 * x * a * b + 4 * (x * x) * (b * b) =
      (2 * x * a - 3 * b) * (2 * x * a - 3 * b) + (4 * (x * x) - 9) * (b * b) := by
  have h1 : (2 * x * a - 3 * b) * (2 * x * a - 3 * b) =
      4 * (x * x) * (a * a) - 12 * x * a * b + 9 * (b * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : (2 * x * a) * (2 * x * a) = 4 * (x * x) * (a * a) := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have hb : (2 * x * a) * (3 * b) = 6 * x * a * b := by
      have h6 : (6 : Int) = 2 * 3 := rfl
      rw [h6]; ac_rfl
    have hc : (3 * b) * (2 * x * a) = 6 * x * a * b := by
      have h6 : (6 : Int) = 3 * 2 := rfl
      rw [h6]; ac_rfl
    have hd : (3 * b) * (3 * b) = 9 * (b * b) := by
      have h9 : (9 : Int) = 3 * 3 := rfl
      rw [h9]; ac_rfl
    have h12 : 12 * x * a * b = 6 * x * a * b + 6 * x * a * b := by
      have : (12 : Int) = 6 + 6 := rfl
      rw [this, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [ha, hb, hc, hd, h12]
    omega
  have h2 : (4 * (x * x) - 9) * (b * b) = 4 * (x * x) * (b * b) - 9 * (b * b) := by
    rw [Int.sub_mul]
  rw [h1, h2]
  omega

/-- Strict positivity of the Sp(2) quadratic form whenever 4*x^2 > 9 and (a, b) != (0, 0). -/
theorem sp2_quadratic_pos (x a b : Int) (hx : 9 < 4 * (x * x)) (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < 4 * (x * x) * (a * a) - 12 * x * a * b + 4 * (x * x) * (b * b) := by
  rw [sp2_quadratic_sos]
  have hsq1 : 0 ≤ (2 * x * a - 3 * b) * (2 * x * a - 3 * b) := sq_nonneg_int _
  have hdisc : 0 < 4 * (x * x) - 9 := by omega
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by
      cases hab with
      | inl h => exact h
      | inr h => exact absurd rfl h
    have hxne : x ≠ 0 := by
      intro hx0
      subst hx0
      omega
    have h2xa : 2 * x * a - 3 * 0 ≠ 0 := by
      intro h0
      have hprod : (2 * x) * a = 0 := by omega
      rcases Int.mul_eq_zero.mp hprod with h2x | ha0
      · omega
      · exact ha ha0
    have hpos := sq_pos_of_ne_zero _ h2xa
    simp only [Int.mul_zero, Int.add_zero]
    exact hpos
  · have hb2 : 0 < b * b := sq_pos_of_ne_zero b hb
    have hterm2 : 0 < (4 * (x * x) - 9) * (b * b) := Int.mul_pos hdisc hb2
    omega

/-- Exact universal Leibniz alternating-series decrease bound for Sp(2) on 0 < x <= 3/2:
    for all k : Nat, (9/4)*(2k+3) < 4*(k+1)*(k+3)*(2k+1), cleared of denominator 4. -/
theorem sp2_alternating_ratio_lt_one (k : Nat) :
    9 * (2 * k + 3) < 16 * (k + 1) * (k + 3) * (2 * k + 1) := by
  have ha : 1 ≤ k + 1 := by omega
  have hb : 3 ≤ k + 3 := by omega
  have h1 : 3 ≤ (k + 1) * (k + 3) := Nat.mul_le_mul ha hb
  have h2 : 48 ≤ 16 * (k + 1) * (k + 3) := by
    have : 16 * (k + 1) * (k + 3) = 16 * ((k + 1) * (k + 3)) := by rw [Nat.mul_assoc]
    omega
  have h3 : 48 * (2 * k + 1) ≤ 16 * (k + 1) * (k + 3) * (2 * k + 1) :=
    Nat.mul_le_mul_right (2 * k + 1) h2
  omega

/-- Exact lower-bound positivity for Sp(2) truncated Leibniz bound 4 - x^2 > 0 on 0 < x <= 3/2. -/
theorem sp2_small_x_lower_bound (p q : Int) (hp : 0 < p) (hq : 0 < q) (hle : 2 * p ≤ 3 * q) :
    0 < 4 * (q * q) - p * p := by
  have h1 : (2 * p) * (2 * p) ≤ (3 * q) * (3 * q) :=
    Int.mul_le_mul hle hle (by omega) (by omega)
  have h4p2 : (2 * p) * (2 * p) = 4 * (p * p) := by
    have h4 : (4 : Int) = 2 * 2 := rfl
    rw [h4]; ac_rfl
  have h9q2 : (3 * q) * (3 * q) = 9 * (q * q) := by
    have h9 : (9 : Int) = 3 * 3 := rfl
    rw [h9]; ac_rfl
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  omega

/-- Exact algebraic cancellation identity for the Bessel-Riccati third derivative (Theorem 2(d)):
    at any critical point of r' (cleared: c * r = (2 * r * x + c) * x * rp),
    the cleared third derivative collapses identically to -2 * rp * x^2 * (x * rp + 2 * r). -/
theorem bessel_riccati_cancellation (c x r rp : Int)
    (hcrit : c * r = (2 * r * x + c) * x * rp) :
    (-2 * (rp * rp)) * (x * x * x) + 2 * c * x * rp - 2 * c * r =
      -2 * rp * (x * x) * (x * rp + 2 * r) := by
  have hsub : 2 * c * r = 4 * r * (x * x) * rp + 2 * c * x * rp := by
    have h2 : 2 * (c * r) = 2 * ((2 * r * x + c) * x * rp) := congrArg (2 * ·) hcrit
    rw [Int.add_mul, Int.add_mul, Int.mul_add] at h2
    have t0 : 2 * (c * r) = 2 * c * r := by ac_rfl
    have t1 : 2 * (2 * r * x * x * rp) = 4 * r * (x * x) * rp := by
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    have t2 : 2 * (c * x * rp) = 2 * c * x * rp := by ac_rfl
    rw [t0, t1, t2] at h2
    exact h2
  have hrhs : -2 * rp * (x * x) * (x * rp + 2 * r) =
      (-2 * (rp * rp)) * (x * x * x) - 4 * r * (x * x) * rp := by
    rw [Int.mul_add]
    have u1 : -2 * rp * (x * x) * (x * rp) = (-2 * (rp * rp)) * (x * x * x) := by ac_rfl
    have u2 : -2 * rp * (x * x) * (2 * r) = -(4 * r * (x * x) * rp) := by
      have hneg : -2 * rp * (x * x) * (2 * r) = -(2 * rp * (x * x) * (2 * r)) := by
        simp only [Int.neg_mul]
      rw [hneg]
      congr 1
      have h4 : (4 : Int) = 2 * 2 := rfl
      rw [h4]; ac_rfl
    rw [u1, u2]
    omega
  rw [hsub, hrhs]
  omega

/-- Strict negativity of the cleared Bessel-Riccati third derivative at any critical point of r'. -/
theorem bessel_riccati_third_deriv_neg (c x r rp : Int)
    (hx : 0 < x) (hr : 0 < r) (hrp : 0 < rp)
    (hcrit : c * r = (2 * r * x + c) * x * rp) :
    (-2 * (rp * rp)) * (x * x * x) + 2 * c * x * rp - 2 * c * r < 0 := by
  rw [bessel_riccati_cancellation c x r rp hcrit]
  have hx2 : 0 < x * x := Int.mul_pos hx hx
  have hxr : 0 < x * rp := Int.mul_pos hx hrp
  have hsum : 0 < x * rp + 2 * r := by omega
  have hpos : 0 < 2 * rp * (x * x) * (x * rp + 2 * r) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hrp) hx2) hsum
  have hneg : -2 * rp * (x * x) * (x * rp + 2 * r) = -(2 * rp * (x * x) * (x * rp + 2 * r)) := by
    simp only [Int.neg_mul]
  omega

/-- Core sign positivity for Theorem 2(a): at any stationary point of r_N(b),
    (1 - r_N^2)*r_{N-1}'*b^2 + N*r_N > 0. -/
theorem verblunsky_second_deriv_pos (N : Nat) (omr2 dr_prev b r : Int)
    (hN : N ≥ 1) (hom : 0 < omr2) (hdr : 0 ≤ dr_prev) (hb : 0 < b) (hr : 0 < r) :
    0 < omr2 * dr_prev * (b * b) + (N : Int) * r := by
  have hb2 : 0 < b * b := Int.mul_pos hb hb
  have ht1 : 0 ≤ omr2 * dr_prev * (b * b) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) hdr) (by omega)
  have hNi : (0 : Int) < (N : Int) := by omega
  have ht2 : 0 < (N : Int) * r := Int.mul_pos hNi hr
  omega

end ClassicalGroupPositivity
