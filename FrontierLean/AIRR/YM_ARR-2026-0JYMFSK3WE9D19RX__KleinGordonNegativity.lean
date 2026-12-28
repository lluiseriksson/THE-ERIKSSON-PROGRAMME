-- Vendored immutable v2 (TEP-BUILDER v2 Sprint 5) from ARR-2026-0JYMFSK3WE9D19RX (papers/2026/12/0J/ARR-2026-0JYMFSK3WE9D19RX/versions/v2/src/lean/QuantitativeReehSchlieder/KleinGordonNegativity.lean).

/-
  KleinGordonNegativity.lean
  Substantive universally quantified polynomial theorems for Theorem 1.5(c):
  (1) d = 1 exact algebraic factorization & degree-10 SOS identity,
  (2) Rational-cleared strict positivity over ALL rationals y = yN/yD, w = wN/wD
      with y^2 > 1 and 0 < y^2 * w <= 1,
  (3) d = 2 universal coefficient decrease |beta_{k+1}| < |beta_k| for all k >= 1,
  (4) d = 2 universal N = 7 tail-bound positivity certificate over ALL rationals x = p/q in (0, 1/5]
      (the real-variable conclusion uses the analytic argument in the paper).
  Pure Init (Lean 4.36.0), zero Mathlib, no unfinished proofs, constructive.
-/

namespace QuantitativeReehSchlieder

private theorem mul_pos_int {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem mul_nonneg_int {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb

/-- Universal algebraic factorization (Theorem 1.5(c)(i)):
    (y^2 + w)(y^2 - w)^2 - y^6(1 - w)^2 = w(2 y^6 - y^4 - y^6 w - y^2 w + w^2). -/
theorem kg_factorization_universal (y w : Int) :
    (y * y + w) * ((y * y - w) * (y * y - w)) - (y ^ 6) * ((1 - w) * (1 - w)) =
      w * (2 * (y ^ 6) - y ^ 4 - (y ^ 6) * w - (y * y) * w + w * w) := by
  have hy4 : y ^ 4 = (y * y) * (y * y) := by simp [Int.pow_succ, Int.mul_assoc]
  have hy6 : y ^ 6 = (y * y) * (y * y) * (y * y) := by simp [Int.pow_succ, Int.mul_assoc]
  rw [hy4, hy6]
  generalize y * y = u
  have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
  rw [h2 (u * u * u)]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Universal degree-10 SOS decomposition (Theorem 1.5(c)(i)):
    y^4 P(y, w) = (y^2 - 1)^2 (2 y^6 + 2 y^4 + 2 y^2 + 1) + (1 - y^2 w)(y^8 + y^4 - y^2 w - 1). -/
theorem kg_sos_identity_universal (y w : Int) :
    (y ^ 4) * (2 * (y ^ 6) - y ^ 4 - (y ^ 6) * w - (y * y) * w + w * w) =
      ((y * y - 1) * (y * y - 1)) * (2 * (y ^ 6) + 2 * (y ^ 4) + 2 * (y * y) + 1)
      + (1 - (y * y) * w) * (y ^ 8 + y ^ 4 - (y * y) * w - 1) := by
  have hy4 : y ^ 4 = (y * y) * (y * y) := by simp [Int.pow_succ, Int.mul_assoc]
  have hy6 : y ^ 6 = (y * y) * (y * y) * (y * y) := by simp [Int.pow_succ, Int.mul_assoc]
  have hy8 : y ^ 8 = (y * y) * (y * y) * (y * y) * (y * y) := by simp [Int.pow_succ, Int.mul_assoc]
  rw [hy4, hy6, hy8]
  generalize y * y = u
  have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
  rw [h2 (u * u * u), h2 (u * u), h2 u]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_left_comm, Int.mul_comm]
  omega

/-- Rational-cleared pointwise strict positivity (Theorem 1.5(c)(i)):
    Let y = yN/yD and w = wN/wD be ANY rationals with y^2 > 1 and 0 < y^2 * w <= 1.
    Setting u := yN^2 > d := yD^2 > 0 and v := wN > 0, e := wD > 0 with u * v <= d * e,
    the cleared numerator of y^4 * P(y, w) is STRICTLY POSITIVE. -/
theorem kg_pointwise_strict_pos_rational (u d v e : Int)
    (hd : 0 < d) (he : 0 < e) (hu : d < u) (huv_le : u * v ≤ d * e) :
    0 < ((u - d) * (u - d)) * (2 * (u * u * u) + 2 * (u * u * d) + 2 * (u * d * d) + d * d * d) * (e * e)
        + (d * e - u * v) * (u * u * u * u * e + u * u * d * d * e - u * v * d * d * d - d * d * d * d * e) := by
  have hu_pos : 0 < u := by omega
  have humd : 0 < u - d := by omega
  have hsq : 0 < (u - d) * (u - d) := mul_pos_int humd humd
  have hu2 : 0 < u * u := mul_pos_int hu_pos hu_pos
  have hu3 : 0 < u * u * u := mul_pos_int hu2 hu_pos
  have hd2 : 0 < d * d := mul_pos_int hd hd
  have hd3 : 0 < d * d * d := mul_pos_int hd2 hd
  have hu2d : 0 < u * u * d := mul_pos_int hu2 hd
  have hud2 : 0 < u * d * d := mul_pos_int (mul_pos_int hu_pos hd) hd
  have hpoly : 0 < 2 * (u * u * u) + 2 * (u * u * d) + 2 * (u * d * d) + d * d * d := by omega
  have he2 : 0 < e * e := mul_pos_int he he
  have hterm1 : 0 < ((u - d) * (u - d)) * (2 * (u * u * u) + 2 * (u * u * d) + 2 * (u * d * d) + d * d * d) * (e * e) :=
    mul_pos_int (mul_pos_int hsq hpoly) he2
  have hf1 : 0 ≤ d * e - u * v := by omega
  have hd_le_u : d ≤ u := by omega
  have hd2_le_u2 : d * d ≤ u * u := by
    have h1 : d * d ≤ d * u := Int.mul_le_mul_of_nonneg_left hd_le_u (by omega)
    have h2 : d * u ≤ u * u := Int.mul_le_mul_of_nonneg_right hd_le_u (by omega)
    omega
  have hd4_le_u4 : d * d * d * d ≤ u * u * u * u := by
    have h1 : (d * d) * (d * d) ≤ (d * d) * (u * u) := Int.mul_le_mul_of_nonneg_left hd2_le_u2 (by omega)
    have h2 : (d * d) * (u * u) ≤ (u * u) * (u * u) := Int.mul_le_mul_of_nonneg_right hd2_le_u2 (by omega)
    have e1 : (d * d) * (d * d) = d * d * d * d := by simp only [Int.mul_assoc]
    have e2 : (u * u) * (u * u) = u * u * u * u := by simp only [Int.mul_assoc]
    omega
  have hd4_le_u2d2 : d * d * d * d ≤ u * u * d * d := by
    have h1 : (d * d) * (d * d) ≤ (u * u) * (d * d) := Int.mul_le_mul_of_nonneg_right hd2_le_u2 (by omega)
    have e1 : (d * d) * (d * d) = d * d * d * d := by simp only [Int.mul_assoc]
    have e2 : (u * u) * (d * d) = u * u * d * d := by simp only [Int.mul_assoc]
    omega
  have h4e : d * d * d * d * e ≤ u * u * u * u * e :=
    Int.mul_le_mul_of_nonneg_right hd4_le_u4 (by omega)
  have h22e : d * d * d * d * e ≤ u * u * d * d * e :=
    Int.mul_le_mul_of_nonneg_right hd4_le_u2d2 (by omega)
  have huv_d3 : u * v * d * d * d ≤ d * d * d * d * e := by
    have h1 : (u * v) * (d * d * d) ≤ (d * e) * (d * d * d) :=
      Int.mul_le_mul_of_nonneg_right huv_le (by omega)
    have heq1 : (u * v) * (d * d * d) = u * v * d * d * d := by simp only [Int.mul_assoc]
    have heq2 : (d * e) * (d * d * d) = d * d * d * d * e := by
      simp only [Int.mul_left_comm, Int.mul_comm]
    omega
  have hf2 : 0 ≤ u * u * u * u * e + u * u * d * d * e - u * v * d * d * d - d * d * d * d * e := by
    omega
  have hterm2 : 0 ≤ (d * e - u * v) * (u * u * u * u * e + u * u * d * d * e - u * v * d * d * d - d * d * d * d * e) :=
    mul_nonneg_int hf1 hf2
  omega

/-- Universal strict decrease of the d = 2 elliptic B_2(x) tail coefficients |beta_{k+1}| < |beta_k|
    for every k >= 1 (Theorem 1.5(c)(ii)):
      4 (k+1)(k+3)(k^2+k+1) - (2k-1)(2k+1)(k^2+3k+3) = 8 k^3 + 21 k^2 + 31 k + 15 > 0. -/
theorem kg_d2_beta_strictly_decreasing (k : Int) (hk : 1 ≤ k) :
    (2 * k - 1) * (2 * k + 1) * (k * k + 3 * k + 3) <
      4 * (k + 1) * (k + 3) * (k * k + k + 1) := by
  have hk2 : 1 ≤ k * k := by
    have h1 : k * 1 ≤ k * k := Int.mul_le_mul_of_nonneg_left hk (by omega)
    omega
  have hk3 : 1 ≤ k * k * k := by
    have h1 : 1 * k ≤ (k * k) * k := Int.mul_le_mul_of_nonneg_right hk2 (by omega)
    omega
  have hdiff : 4 * (k + 1) * (k + 3) * (k * k + k + 1) - (2 * k - 1) * (2 * k + 1) * (k * k + 3 * k + 3) =
      8 * (k * k * k) + 21 * (k * k) + 31 * k + 15 := by
    have h2 : ∀ z : Int, 2 * z = z + z := fun z => by omega
    have h3 : ∀ z : Int, 3 * z = z + z + z := fun z => by omega
    have hk3_eq : k + 3 = k + 1 + 1 + 1 := by omega
    have h3_eq : (3 : Int) = 1 + 1 + 1 := by omega
    have h4 : ∀ z : Int, 4 * z = z + z + z + z := fun z => by omega
    have h8 : ∀ z : Int, 8 * z = z + z + z + z + z + z + z + z := fun z => by omega
    have h21 : ∀ z : Int, 21 * z = 10 * z + 10 * z + z := fun z => by omega
    have h10 : ∀ z : Int, 10 * z = z + z + z + z + z + z + z + z + z + z := fun z => by omega
    have h31 : ∀ z : Int, 31 * z = 10 * z + 10 * z + 10 * z + z := fun z => by omega
    rw [h4 (k + 1), hk3_eq, h2 k, h3 k, h3_eq, h8 (k * k * k), h21 (k * k), h31 k, h10 (k * k), h10 k]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one, Int.mul_left_comm, Int.mul_comm]
    omega
  omega

/-- Universal rational-cleared N = 7 tail-bound positivity certificate for d = 2 Klein-Gordon
    (Theorem 1.5(c)(ii)): for EVERY rational x = p/q in (0, 1/5],
      1/16384 - (15626227 / 1073741824) * x^4 > 0,
    the final scalar comparison only. -/
theorem kg_d2_tail_certificate_rational (p q : Int)
    (hp : 0 < p) (h5 : 5 * p ≤ q) :
    16384 * 15626227 * (p * p * p * p) < 1073741824 * (q * q * q * q) := by
  have h5p_pos : 0 < 5 * p := by omega
  have hq_pos : 0 < q := by omega
  have h2 : (5 * p) * (5 * p) ≤ q * q := by
    have a : (5 * p) * (5 * p) ≤ (5 * p) * q := Int.mul_le_mul_of_nonneg_left h5 (by omega)
    have b : (5 * p) * q ≤ q * q := Int.mul_le_mul_of_nonneg_right h5 (by omega)
    omega
  have h4 : ((5 * p) * (5 * p)) * ((5 * p) * (5 * p)) ≤ (q * q) * (q * q) := by
    have h2_nn : 0 ≤ (5 * p) * (5 * p) := Int.mul_nonneg (by omega) (by omega)
    have hq2_nn : 0 ≤ q * q := Int.mul_nonneg (by omega) (by omega)
    have a : ((5 * p) * (5 * p)) * ((5 * p) * (5 * p)) ≤ ((5 * p) * (5 * p)) * (q * q) :=
      Int.mul_le_mul_of_nonneg_left h2 h2_nn
    have b : ((5 * p) * (5 * p)) * (q * q) ≤ (q * q) * (q * q) :=
      Int.mul_le_mul_of_nonneg_right h2 hq2_nn
    omega
  have h625 : 625 * (p * p * p * p) ≤ q * q * q * q := by
    have h54 : (5 : Int) * 5 * (5 * 5) = 625 := rfl
    have heqL : ((5 * p) * (5 * p)) * ((5 * p) * (5 * p)) = 625 * (p * p * p * p) := by
      calc ((5 * p) * (5 * p)) * ((5 * p) * (5 * p))
          = (5 * 5 * (5 * 5)) * (p * p * p * p) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 625 * (p * p * p * p) := by rw [h54]
    have heqR : (q * q) * (q * q) = q * q * q * q := by simp only [Int.mul_assoc]
    omega
  have hp4_pos : 0 < p * p * p * p :=
    mul_pos_int (mul_pos_int (mul_pos_int hp hp) hp) hp
  have hscale : 1073741824 * (625 * (p * p * p * p)) ≤ 1073741824 * (q * q * q * q) :=
    Int.mul_le_mul_of_nonneg_left h625 (by decide)
  have hassoc : 1073741824 * (625 * (p * p * p * p)) = (1073741824 * 625) * (p * p * p * p) :=
    (Int.mul_assoc 1073741824 625 (p * p * p * p)).symm
  have hgap : (16384 * 15626227 : Int) * (p * p * p * p) <
      (1073741824 * 625 : Int) * (p * p * p * p) := by
    have hdiff : 0 < ((1073741824 * 625 : Int) - 16384 * 15626227) * (p * p * p * p) :=
      mul_pos_int (by decide) hp4_pos
    rw [Int.sub_mul] at hdiff
    omega
  omega

end QuantitativeReehSchlieder
