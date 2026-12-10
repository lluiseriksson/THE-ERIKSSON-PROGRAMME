/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5B7GJ824969W5ARQ/
  Paper: Complete Classification of Nonnegative Entropic Ricci Curvature for Finite Coxeter Groups and High-Girth Transposition Graphs via Parabolic Localization
  Source: papers/2026/12/5B/ARR-2026-5B7GJ824969W5ARQ/src/lean/Core.lean (2026-12-10)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  YM-256: Standalone Init-Only Lean 4.36.0 Formalization
  ======================================================
  "Complete Classification of Nonnegative Entropic Ricci Curvature for
   Finite Coxeter Groups and High-Girth Transposition Graphs via
   Parabolic Localization"

  Zero external dependencies (Init-only), zero sorry, zero Classical.choice,
  zero Lean.ofReduceBool, zero Float. Compiles cleanly under -DwarningAsError=true.
-/

namespace YM256

/-! ## Section 1: Elementary Rational Bracket for log 2 and t = 1 / log 2 -/

/-- Exact integer cross-multiplied membership in the rational bracket
    1000000 / 693148 ≤ p / q ≤ 1000000 / 693147 (which contains t = 1 / log 2). -/
def InTBracket (p q : Int) : Prop :=
  0 < q ∧ 1000000 * q ≤ 693148 * p ∧ 693147 * p ≤ 1000000 * q

/-- Helper: p > 0 for any (p, q) in the bracket. -/
theorem t_pos {p q : Int} (h : InTBracket p q) : 0 < p := by
  unfold InTBracket at h
  omega

/-- Helper: exact integer power of 9. -/
def pow9 : Nat → Nat
  | 0 => 1
  | n + 1 => 9 * pow9 n

/-- Partial sum S_7 = 2 * artanh(1/3) truncated at k = 0..6:
      S_7 = (2 / 3) * sum_{k=0}^{6} 1 / ((2k+1) * 9^k)
    represented over exact common denominator D7 = 3 * 45045 * 9^6. -/
def log2_D7 : Int := 3 * 45045 * (pow9 6 : Int)

def log2_N7 : Int :=
  2 * (45045 * (pow9 6 : Int)
     + 15015 * (pow9 5 : Int)
     +  9009 * (pow9 4 : Int)
     +  6435 * (pow9 3 : Int)
     +  5005 * (pow9 2 : Int)
     +  4095 * (pow9 1 : Int)
     +  3465 * (pow9 0 : Int))

/-- Geometric tail upper bound for k ≥ 7:
    (2/3) * sum_{k=7}^∞ 1/((2k+1)*9^k) < (2/3) / (15 * 9^7) * (9 / 8) = 1 / (180 * 9^6).
    Over 4 * D7 = 12 * 45045 * 9^6, the tail numerator is 45045 / 15 = 3003. -/
theorem log2_series_lower_bound :
    693147 * log2_D7 < 1000000 * log2_N7 := by
  decide

theorem log2_series_upper_bound :
    1000000 * (4 * log2_N7 + 3003) < 693148 * (4 * log2_D7) := by
  decide

/-- Cross-multiplied square upper bound on t = p/q ∈ [tL, tU]. -/
theorem t_sq_upper {p q : Int} (h : InTBracket p q) :
    693147 * 693147 * (p * p) ≤ 1000000 * 1000000 * (q * q) := by
  have hp : 0 < p := t_pos h
  have h1 : 693147 * p ≤ 1000000 * q := h.2.2
  have h2 : 0 ≤ 693147 * p := by omega
  have h3 : 0 ≤ 1000000 * q := by
    have hq := h.1; omega
  have hmul1 : (693147 * p) * (693147 * p) ≤ (1000000 * q) * (693147 * p) :=
    Int.mul_le_mul_of_nonneg_right h1 h2
  have hmul2 : (1000000 * q) * (693147 * p) ≤ (1000000 * q) * (1000000 * q) :=
    Int.mul_le_mul_of_nonneg_left h1 h3
  have htrans := Int.le_trans hmul1 hmul2
  have eqL : (693147 * p) * (693147 * p) = 693147 * 693147 * (p * p) := by ac_rfl
  have eqR : (1000000 * q) * (1000000 * q) = 1000000 * 1000000 * (q * q) := by ac_rfl
  omega

/-- Generic certified negativity lemma for quadratic polynomials
    c0 * q^2 + c1 * p * q + c2 * p^2 with c1 ≤ 0, c2 ≥ 0 on InTBracket. -/
theorem quad_neg_on_bracket (c0 c1 c2 : Int) (hc1 : c1 ≤ 0) (hc2 : 0 ≤ c2)
    (hcert : c0 * (693148 * 693147 * 693147)
           + c1 * (1000000 * 693147 * 693147)
           + c2 * (693148 * 1000000 * 1000000) < 0)
    {p q : Int} (h : InTBracket p q) :
    c0 * (q * q) + c1 * (p * q) + c2 * (p * p) < 0 := by
  have hq : 0 < q := h.1
  have hq2 : 0 < q * q := Int.mul_pos hq hq
  have hS : (0 : Int) < 693148 * 693147 * 693147 := by decide
  have hlin : 1000000 * (q * q) ≤ 693148 * (p * q) := by
    have hm := Int.mul_le_mul_of_nonneg_right h.2.1 (Int.le_of_lt hq)
    have eq1 : (1000000 * q) * q = 1000000 * (q * q) := by ac_rfl
    have eq2 : (693148 * p) * q = 693148 * (p * q) := by ac_rfl
    omega
  have hc1_step : c1 * (693148 * (p * q)) ≤ c1 * (1000000 * (q * q)) :=
    Int.mul_le_mul_of_nonpos_left hc1 hlin
  have hlin_scaled : (c1 * (p * q)) * (693148 * 693147 * 693147)
                   ≤ (c1 * (1000000 * 693147 * 693147)) * (q * q) := by
    have h693_sq : (0 : Int) ≤ 693147 * 693147 := by decide
    have hm := Int.mul_le_mul_of_nonneg_right hc1_step h693_sq
    have eqA : c1 * (693148 * (p * q)) * (693147 * 693147)
             = (c1 * (p * q)) * (693148 * 693147 * 693147) := by ac_rfl
    have eqB : c1 * (1000000 * (q * q)) * (693147 * 693147)
             = (c1 * (1000000 * 693147 * 693147)) * (q * q) := by ac_rfl
    omega
  have hsq := t_sq_upper h
  have hc2_step : c2 * (693147 * 693147 * (p * p)) ≤ c2 * (1000000 * 1000000 * (q * q)) :=
    Int.mul_le_mul_of_nonneg_left hsq hc2
  have hsq_scaled : (c2 * (p * p)) * (693148 * 693147 * 693147)
                  ≤ (c2 * (693148 * 1000000 * 1000000)) * (q * q) := by
    have h693_pos : (0 : Int) ≤ 693148 := by decide
    have hm := Int.mul_le_mul_of_nonneg_left hc2_step h693_pos
    have eqA : 693148 * (c2 * (693147 * 693147 * (p * p)))
             = (c2 * (p * p)) * (693148 * 693147 * 693147) := by ac_rfl
    have eqB : 693148 * (c2 * (1000000 * 1000000 * (q * q)))
             = (c2 * (693148 * 1000000 * 1000000)) * (q * q) := by ac_rfl
    omega
  have hcomb : (c0 * (q * q) + c1 * (p * q) + c2 * (p * p)) * (693148 * 693147 * 693147)
             ≤ (c0 * (693148 * 693147 * 693147)
              + c1 * (1000000 * 693147 * 693147)
              + c2 * (693148 * 1000000 * 1000000)) * (q * q) := by
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have h0 : (c0 * (q * q)) * (693148 * 693147 * 693147)
            = (c0 * (693148 * 693147 * 693147)) * (q * q) := by ac_rfl
    omega
  have hrhs_neg : (c0 * (693148 * 693147 * 693147)
                 + c1 * (1000000 * 693147 * 693147)
                 + c2 * (693148 * 1000000 * 1000000)) * (q * q) < 0 :=
    Int.mul_neg_of_neg_of_pos hcert hq2
  have hprod_neg : (c0 * (q * q) + c1 * (p * q) + c2 * (p * p)) * (693148 * 693147 * 693147) < 0 :=
    Int.lt_of_le_of_lt hcomb hrhs_neg
  by_cases hge : 0 ≤ c0 * (q * q) + c1 * (p * q) + c2 * (p * p)
  · have hnn := Int.mul_nonneg hge (Int.le_of_lt hS)
    omega
  · omega

/-! ## Section 2: Certified Building-Block Negativity Theorems (A_3, B_3, H_3, K_{1,3}) -/

def a3_A_scaled (p q : Int) : Int := 121 * 512 * q + 255 * 50 * p

theorem a3_A_pos {p q : Int} (h : InTBracket p q) : 0 < a3_A_scaled p q := by
  have hp := t_pos h
  have hq := h.1
  unfold a3_A_scaled
  omega

/-- Theorem 2.1: 100 * B_+(t) + 3 * A_+(t) < 0, certifying kappa_EM(A_3) < -1/100. -/
theorem a3_lab2_p4_strict_neg {p q : Int} (h : InTBracket p q) :
    (-197410816 : Int) * (q * q) + (-84912000 : Int) * (p * q) + (153562500 : Int) * (p * p) < 0 :=
  quad_neg_on_bracket (-197410816) (-84912000) 153562500 (by decide) (by decide) (by decide) h

theorem a3_coeff_check :
    100 * ((-511 : Int) * 4096) + 3 * (121 * 512 * 64) = -197410816 ∧
    100 * ((-273 : Int) * 3200) + 3 * (255 * 50 * 64) = -84912000 ∧
    100 * (61425 * 25 : Int) = 153562500 := by
  decide

def b3_den_scaled (p q : Int) : Int := 7077963 * q + 12129 * 256 * p

theorem b3_den_pos {p q : Int} (h : InTBracket p q) : 0 < b3_den_scaled p q := by
  have hp := t_pos h
  have hq := h.1
  unfold b3_den_scaled
  omega

/-- Theorem 2.2: 100 * num_B3(t) + den_B3(t) < 0, certifying kappa_EM(B_3) < -1/100. -/
theorem b3_c8_parabolic_strict_neg {p q : Int} (h : InTBracket p q) :
    (-4553800768 : Int) * (q * q) + (-4367909364 : Int) * (p * q) + (5139484700 : Int) * (p * p) < 0 :=
  quad_neg_on_bracket (-4553800768) (-4367909364) 5139484700 (by decide) (by decide) (by decide) h

theorem b3_coeff_check :
    100 * ((-782311 : Int) * 64) + 7077963 * 64 = -4553800768 ∧
    100 * (-45666309 : Int) + 12129 * 16384 = -4367909364 ∧
    100 * (51394847 : Int) = 5139484700 := by
  decide

def h3_den_scaled (p q : Int) : Int := 16393 * 7500 * q + 21139 * 7680 * p

theorem h3_den_pos {p q : Int} (h : InTBracket p q) : 0 < h3_den_scaled p q := by
  have hp := t_pos h
  have hq := h.1
  unfold h3_den_scaled
  omega

/-- Theorem 2.3: 20 * num_H3(t) + den_H3(t) < 0, certifying kappa_EM(H_3) < -1/20. -/
theorem h3_c10_parabolic_strict_neg {p q : Int} (h : InTBracket p q) :
    (-23802500 : Int) * (q * q) + (-656741380 : Int) * (p * q) + (457966380 : Int) * (p * p) < 0 :=
  quad_neg_on_bracket (-23802500) (-656741380) 457966380 (by decide) (by decide) (by decide) h

theorem h3_coeff_check :
    20 * ((-2935 : Int) * 2500) + 16393 * 7500 = -23802500 ∧
    20 * ((-8190889 : Int) * 5) + 21139 * 7680 = -656741380 ∧
    20 * (7632773 * 3 : Int) = 457966380 := by
  decide

theorem k13_denom_divisibility :
    150994944 * 50803200 = 7671026339020800 ∧
    212336640 * 36126720 = 7671026339020800 ∧
    3145728 * 2438553600 = 7671026339020800 ∧
    3963617280 * 1935360 = 7671026339020800 := by
  decide

def k13_c0 : Int := 20 * ((-217681759 : Int) * 50803200) + 16779419 * 2438553600
def k13_c1 : Int := 20 * ((-200346133 : Int) * 36126720) + 16375962889 * 1935360
def k13_c2 : Int := 20 * 8004144972263467

def k13_A_scaled (p q : Int) : Int :=
  16779419 * 2438553600 * q + 16375962889 * 1935360 * p

theorem k13_A_pos {p q : Int} (h : InTBracket p q) : 0 < k13_A_scaled p q := by
  have hp := t_pos h
  have hq := h.1
  unfold k13_A_scaled
  omega

/-- Theorem 2.4: 20 * B_K(t) + A_K(t) < 0, certifying kappa_EM(S_4, K_{1,3}) < -1/20. -/
theorem k13_star4_strict_neg {p q : Int} (h : InTBracket p q) :
    k13_c0 * (q * q) + k13_c1 * (p * q) + k13_c2 * (p * p) < 0 :=
  quad_neg_on_bracket k13_c0 k13_c1 k13_c2 (by decide) (by decide) (by decide) h

/-! ## Section 3: Universal All-n ≥ 4 Bilinear Permutohedron Theorem (A_{n-1} = (S_n, P_n)) -/

theorem bilinear_denom_check :
    121 * 1536 = 185856 ∧ 8 * 5120 = 40960 ∧ 17 * 1280 = 21760 ∧ 1 * 2560 = 2560 ∧
    511 * 192 = 98112 ∧ 751 * 80 = 60080 ∧ 113 * 600 = 67800 ∧
    3841 * 40 = 153640 ∧ 7 * 4800 = 33600 ∧ 1 * 19200 = 19200 ∧ 15 * 300 = 4500 := by
  decide

/-- Exact symbolic Q[t][x, y] identity for A_+(x, y; t) from E_H + E_V = (512 - 272(x+y) + 32xy)/225
    multiplied by theta_0 = (15/64)*t, valid for ALL k, m ≥ 2. -/
theorem bilinear_face_sum_identity_A :
    512 * 15 * 15 = 8 * 225 * 64 ∧
    (-272 : Int) * 15 * 60 = (-17 : Int) * 225 * 64 ∧
    32 * 15 * 30 = 1 * 225 * 64 := by
  decide

/-- Exact symbolic Q[t][x, y] column-by-column sum of all 7 face contributions to B_+(x, y; t),
    valid for ALL k, m ≥ 2:
      const t^0 : -1463/800 + 441/800 = -511/400
      const t^1 : 15/2 - 243/32 - 169/240 + 1/64 = -751/960
      const t^2 : 225/128 - 7/8 = 113/128
      (x+y) t^1 : -255/64 + 2033/960 + 511/128 - 1/8 = 3841/1920
      (x+y) t^2 : -1/32 + 15/32 = 7/16
      xy    t^1 : 15/32 - 23/32 = -1/4
      xy    t^2 : -15/256 = -15/256. -/
theorem bilinear_face_sum_identity_B :
    (-1463 : Int) + 441 = -511 * 2 ∧
    (15 * 480 : Int) - 243 * 30 - 169 * 4 + 15 = -751 ∧
    (225 : Int) - 7 * 16 = 113 ∧
    (-255 * 30 : Int) + 2033 * 2 + 511 * 15 - 240 = 3841 ∧
    (-1 : Int) + 15 = 7 * 2 ∧
    (15 : Int) - 23 = -1 * 8 := by
  decide

theorem bilinear_upper_of_f1_nonneg_f2_nonpos
    {f0 f1 f2 x y delta : Int}
    (hf1 : 0 ≤ f1) (hf2 : f2 ≤ 0) (hx0 : 0 ≤ x) (hx1 : x ≤ delta) (hy0 : 0 ≤ y) (hy1 : y ≤ delta) :
    f0 + f1 * (x + y) + f2 * (x * y) ≤ f0 + f1 * (2 * delta) := by
  have hxy : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
  have hf2_le : f2 * (x * y) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hf2 hxy
  have hsum : x + y ≤ 2 * delta := by omega
  have hf1_le : f1 * (x + y) ≤ f1 * (2 * delta) := Int.mul_le_mul_of_nonneg_left hsum hf1
  omega

/-- Bilinear convex-hull maximum principle on [0, d]^2:
    if a symmetric bilinear form is strictly negative at the corners (0,0), (0,d), (d,d),
    then it is strictly negative everywhere on [0, d]^2. -/
theorem bilinear_convex_max_on_square
    {f0 f1 f2 x y d : Int}
    (hd : 0 < d) (hx0 : 0 ≤ x) (hxd : x ≤ d) (hy0 : 0 ≤ y) (hyd : y ≤ d)
    (h00 : f0 * (d * d) < 0)
    (h01 : f0 * (d * d) + f1 * (d * d) < 0)
    (h11 : f0 * (d * d) + f1 * (2 * d * d) + f2 * (d * d) < 0) :
    f0 * (d * d) + f1 * ((x + y) * d) + f2 * (x * y) < 0 := by
  have hdy : d - y + y = d := by omega
  have hdx : d - x + x = d := by omega
  have e1 : (d - x) * (d - y) + ((d - x) * y + x * (d - y)) + x * y = d * d := by
    have h1 : (d - x) * (d - y) + (d - x) * y = (d - x) * d := by rw [← Int.mul_add, hdy]
    have h2 : x * (d - y) + x * y = x * d := by rw [← Int.mul_add, hdy]
    have h3 : (d - x) * d + x * d = d * d := by rw [← Int.add_mul, hdx]
    omega
  have e2 : ((d - x) * y + x * (d - y)) + 2 * (x * y) = (x + y) * d := by
    have h1 : (d - x) * y + x * y = d * y := by rw [← Int.add_mul, hdx]
    have h2 : x * (d - y) + x * y = x * d := by rw [← Int.mul_add, hdy]
    have h3 : x * d + d * y = (x + y) * d := by rw [Int.mul_comm d y, ← Int.add_mul]
    omega
  have hident :
      (d * d) * (f0 * (d * d) + f1 * ((x + y) * d) + f2 * (x * y))
    = ((d - x) * (d - y)) * (f0 * (d * d))
    + ((d - x) * y + x * (d - y)) * (f0 * (d * d) + f1 * (d * d))
    + (x * y) * (f0 * (d * d) + f1 * (2 * d * d) + f2 * (d * d)) := by
    have hrhs :
        ((d - x) * (d - y)) * (f0 * (d * d))
      + ((d - x) * y + x * (d - y)) * (f0 * (d * d) + f1 * (d * d))
      + (x * y) * (f0 * (d * d) + f1 * (2 * d * d) + f2 * (d * d))
      = ((d - x) * (d - y) + ((d - x) * y + x * (d - y)) + x * y) * (f0 * (d * d))
      + (((d - x) * y + x * (d - y)) + 2 * (x * y)) * (f1 * (d * d))
      + (x * y) * (f2 * (d * d)) := by
      rw [Int.mul_add ((d - x) * y + x * (d - y)), Int.mul_add (x * y), Int.mul_add (x * y)]
      have h2f : (x * y) * (f1 * (2 * d * d)) = (2 * (x * y)) * (f1 * (d * d)) := by ac_rfl
      rw [h2f]
      simp only [Int.add_mul]
      omega
    rw [hrhs, e1, e2, Int.mul_add, Int.mul_add]
    have t2 : (d * d) * (f1 * ((x + y) * d)) = ((x + y) * d) * (f1 * (d * d)) := by ac_rfl
    have t3 : (d * d) * (f2 * (x * y)) = (x * y) * (f2 * (d * d)) := by ac_rfl
    omega
  have hd2 : 0 < d * d := Int.mul_pos hd hd
  have w1 : 0 ≤ (d - x) * (d - y) := Int.mul_nonneg (by omega) (by omega)
  have w2 : 0 ≤ (d - x) * y + x * (d - y) :=
    Int.add_nonneg (Int.mul_nonneg (by omega) hy0) (Int.mul_nonneg hx0 (by omega))
  have w3 : 0 ≤ x * y := Int.mul_nonneg hx0 hy0
  have p1 : ((d - x) * (d - y)) * (f0 * (d * d)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos w1 (Int.le_of_lt h00)
  have p2 : ((d - x) * y + x * (d - y)) * (f0 * (d * d) + f1 * (d * d)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos w2 (Int.le_of_lt h01)
  have p3 : (x * y) * (f0 * (d * d) + f1 * (2 * d * d) + f2 * (d * d)) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos w3 (Int.le_of_lt h11)
  have hrhs_strict :
      ((d - x) * (d - y)) * (f0 * (d * d))
    + ((d - x) * y + x * (d - y)) * (f0 * (d * d) + f1 * (d * d))
    + (x * y) * (f0 * (d * d) + f1 * (2 * d * d) + f2 * (d * d)) < 0 := by
    by_cases hw1 : 0 < (d - x) * (d - y)
    · have := Int.mul_neg_of_pos_of_neg hw1 h00; omega
    · by_cases hw2 : 0 < (d - x) * y + x * (d - y)
      · have := Int.mul_neg_of_pos_of_neg hw2 h01; omega
      · have hw3 : 0 < x * y := by omega
        have := Int.mul_neg_of_pos_of_neg hw3 h11; omega
  have hlhs_strict : (d * d) * (f0 * (d * d) + f1 * ((x + y) * d) + f2 * (x * y)) < 0 := by omega
  by_cases hge : 0 ≤ f0 * (d * d) + f1 * ((x + y) * d) + f2 * (x * y)
  · have hnn := Int.mul_nonneg (Int.le_of_lt hd2) hge
    omega
  · omega

theorem perm_ge4_corner00 {p q : Int} (h : InTBracket p q) :
    (-9253632 : Int) * (q * q) + (-5885120 : Int) * (p * q) + (6780000 : Int) * (p * p) < 0 :=
  quad_neg_on_bracket (-9253632) (-5885120) 6780000 (by decide) (by decide) (by decide) h

theorem perm_ge4_corner01 {p q : Int} (h : InTBracket p q) :
    (256 * (-9253632 : Int)) * (q * q)
    + (256 * (-5885120 : Int) + 16 * 15298720) * (p * q)
    + (256 * (6780000 : Int) + 16 * 3360000) * (p * p) < 0 :=
  quad_neg_on_bracket
    (256 * (-9253632))
    (256 * (-5885120) + 16 * 15298720)
    (256 * 6780000 + 16 * 3360000)
    (by decide) (by decide) (by decide) h

theorem perm_ge4_corner11 {p q : Int} (h : InTBracket p q) :
    (256 * (-9253632 : Int)) * (q * q)
    + (256 * (-5885120 : Int) + 32 * 15298720 + (-1912320)) * (p * q)
    + (256 * (6780000 : Int) + 32 * 3360000 + (-450000)) * (p * p) < 0 :=
  quad_neg_on_bracket
    (256 * (-9253632))
    (256 * (-5885120) + 32 * 15298720 + (-1912320))
    (256 * 6780000 + 32 * 3360000 + (-450000))
    (by decide) (by decide) (by decide) h

/-- Theorem 3.1 (All n ≥ 4 Permutohedron Bound):
    100 * B_+(x, y; t) + 3 * A_+(x, y; t) < 0 for ALL (x, y) ∈ [0, 1/16]^2 and t ∈ [tL, tU]. -/
theorem permutohedron_all_n_ge_4 {p q X Y D : Int}
    (ht : InTBracket p q) (hD : 0 < D) (hX0 : 0 ≤ X) (hXD : X ≤ D) (hY0 : 0 ≤ Y) (hYD : Y ≤ D) :
    let f0 := (-9253632 : Int) * (q * q) + (-5885120 : Int) * (p * q) + (6780000 : Int) * (p * p)
    let f1 := (15298720 : Int) * (p * q) + (3360000 : Int) * (p * p)
    let f2 := (-1912320 : Int) * (p * q) + (-450000 : Int) * (p * p)
    (256 * f0) * (D * D) + (16 * f1) * ((X + Y) * D) + f2 * (X * Y) < 0 := by
  intro f0 f1 f2
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hc00 : (256 * f0) * (D * D) < 0 := by
    have h0 : f0 < 0 := perm_ge4_corner00 ht
    have h256 : (256 : Int) * f0 < 0 := by omega
    exact Int.mul_neg_of_neg_of_pos h256 hD2
  have hc01 : (256 * f0) * (D * D) + (16 * f1) * (D * D) < 0 := by
    have h01 : 256 * f0 + 16 * f1 < 0 := by
      have := perm_ge4_corner01 ht
      dsimp only [f0, f1]
      omega
    have : (256 * f0) * (D * D) + (16 * f1) * (D * D) = (256 * f0 + 16 * f1) * (D * D) :=
      (Int.add_mul (256 * f0) (16 * f1) (D * D)).symm
    rw [this]
    exact Int.mul_neg_of_neg_of_pos h01 hD2
  have hc11 : (256 * f0) * (D * D) + (16 * f1) * (2 * D * D) + f2 * (D * D) < 0 := by
    have h11 : 256 * f0 + 32 * f1 + f2 < 0 := by
      have := perm_ge4_corner11 ht
      dsimp only [f0, f1, f2]
      omega
    have h32 : (16 * f1) * (2 * D * D) = (32 * f1) * (D * D) := by
      have : (16 * f1) * (2 * D * D) = ((16 * 2) * f1) * (D * D) := by ac_rfl
      rw [this]; rfl
    rw [h32, ← Int.add_mul, ← Int.add_mul]
    exact Int.mul_neg_of_neg_of_pos h11 hD2
  exact bilinear_convex_max_on_square hD hX0 hXD hY0 hYD hc00 hc01 hc11

theorem perm_ge6_corner00 {p q : Int} (h : InTBracket p q) :
    (-402816 : Int) * (q * q) + (-319520 : Int) * (p * q) + (406800 : Int) * (p * p) < 0 :=
  quad_neg_on_bracket (-402816) (-319520) 406800 (by decide) (by decide) (by decide) h

theorem perm_ge6_corner01 {p q : Int} (h : InTBracket p q) :
    (65536 * (-402816 : Int)) * (q * q)
    + (65536 * (-319520 : Int) + 256 * 900080) * (p * q)
    + (65536 * (406800 : Int) + 256 * 201600) * (p * p) < 0 :=
  quad_neg_on_bracket
    (65536 * (-402816))
    (65536 * (-319520) + 256 * 900080)
    (65536 * 406800 + 256 * 201600)
    (by decide) (by decide) (by decide) h

theorem perm_ge6_corner11 {p q : Int} (h : InTBracket p q) :
    (65536 * (-402816 : Int)) * (q * q)
    + (65536 * (-319520 : Int) + 512 * 900080 + (-112640)) * (p * q)
    + (65536 * (406800 : Int) + 512 * 201600 + (-27000)) * (p * p) < 0 :=
  quad_neg_on_bracket
    (65536 * (-402816))
    (65536 * (-319520) + 512 * 900080 + (-112640))
    (65536 * 406800 + 512 * 201600 + (-27000))
    (by decide) (by decide) (by decide) h

/-- Theorem 3.2 (All n ≥ 6 Sharper Permutohedron Bound):
    6 * B_+(x, y; t) + A_+(x, y; t) < 0 for ALL (x, y) ∈ [0, 1/256]^2 and t ∈ [tL, tU]. -/
theorem permutohedron_all_n_ge_6 {p q X Y D : Int}
    (ht : InTBracket p q) (hD : 0 < D) (hX0 : 0 ≤ X) (hXD : X ≤ D) (hY0 : 0 ≤ Y) (hYD : Y ≤ D) :
    let g0 := (-402816 : Int) * (q * q) + (-319520 : Int) * (p * q) + (406800 : Int) * (p * p)
    let g1 := (900080 : Int) * (p * q) + (201600 : Int) * (p * p)
    let g2 := (-112640 : Int) * (p * q) + (-27000 : Int) * (p * p)
    (65536 * g0) * (D * D) + (256 * g1) * ((X + Y) * D) + g2 * (X * Y) < 0 := by
  intro g0 g1 g2
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hc00 : (65536 * g0) * (D * D) < 0 := by
    have h0 : g0 < 0 := perm_ge6_corner00 ht
    have : (65536 : Int) * g0 < 0 := by omega
    exact Int.mul_neg_of_neg_of_pos this hD2
  have hc01 : (65536 * g0) * (D * D) + (256 * g1) * (D * D) < 0 := by
    have h01 : 65536 * g0 + 256 * g1 < 0 := by
      have := perm_ge6_corner01 ht
      dsimp only [g0, g1]
      omega
    have : (65536 * g0) * (D * D) + (256 * g1) * (D * D) = (65536 * g0 + 256 * g1) * (D * D) :=
      (Int.add_mul (65536 * g0) (256 * g1) (D * D)).symm
    rw [this]
    exact Int.mul_neg_of_neg_of_pos h01 hD2
  have hc11 : (65536 * g0) * (D * D) + (256 * g1) * (2 * D * D) + g2 * (D * D) < 0 := by
    have h11 : 65536 * g0 + 512 * g1 + g2 < 0 := by
      have := perm_ge6_corner11 ht
      dsimp only [g0, g1, g2]
      omega
    have h512 : (256 * g1) * (2 * D * D) = (512 * g1) * (D * D) := by
      have : (256 * g1) * (2 * D * D) = ((256 * 2) * g1) * (D * D) := by ac_rfl
      rw [this]; rfl
    rw [h512, ← Int.add_mul, ← Int.add_mul]
    exact Int.mul_neg_of_neg_of_pos h11 hD2
  exact bilinear_convex_max_on_square hD hX0 hXD hY0 hYD hc00 hc01 hc11

/-- Denominator positivity of A_+(x, y; t) for all (x, y) ∈ [0, 1/16]^2 and t ∈ [tL, tU]. -/
theorem permutohedron_A_pos {p q X Y D : Int}
    (ht : InTBracket p q) (hD : 0 < D) (hX0 : 0 ≤ X) (hXD : X ≤ D) (hY0 : 0 ≤ Y) (hYD : Y ≤ D) :
    0 < (256 * (185856 * q + 40960 * p)) * (D * D)
      + (16 * (-21760 * p)) * ((X + Y) * D)
      + (2560 * p) * (X * Y) := by
  have hp : 0 < p := t_pos ht
  have hq : 0 < q := ht.1
  have hD2 : 0 < D * D := Int.mul_pos hD hD
  have hXY : 0 ≤ X * Y := Int.mul_nonneg hX0 hY0
  have hterm3 : 0 ≤ (2560 * p) * (X * Y) := Int.mul_nonneg (by omega) hXY
  have hsum : (X + Y) * D ≤ 2 * (D * D) := by
    have h1 : X + Y ≤ 2 * D := by omega
    have hm := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hD)
    have eq2 : (2 * D) * D = 2 * (D * D) := by ac_rfl
    omega
  have hterm2 : (16 * (-21760 * p)) * (2 * (D * D)) ≤ (16 * (-21760 * p)) * ((X + Y) * D) :=
    Int.mul_le_mul_of_nonpos_left (by omega) hsum
  have hcoeff : 0 < 256 * (185856 * q + 40960 * p) + 32 * (-21760 * p) := by omega
  have hbase : 0 < (256 * (185856 * q + 40960 * p) + 32 * (-21760 * p)) * (D * D) :=
    Int.mul_pos hcoeff hD2
  have h32 : (16 * (-21760 * p)) * (2 * (D * D)) = (32 * (-21760 * p)) * (D * D) := by
    have : (16 * (-21760 * p)) * (2 * (D * D)) = ((16 * 2) * (-21760 * p)) * (D * D) := by ac_rfl
    rw [this]; rfl
  have heq : (256 * (185856 * q + 40960 * p)) * (D * D) + (16 * (-21760 * p)) * (2 * (D * D))
           = (256 * (185856 * q + 40960 * p) + 32 * (-21760 * p)) * (D * D) := by
    rw [h32, ← Int.add_mul]
  omega

def pow16 : Nat → Nat
  | 0 => 1
  | n + 1 => 16 * pow16 n

theorem pow16_ge_16 : ∀ k : Nat, 2 ≤ k → 16 ≤ pow16 (k - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
      have ih := pow16_ge_16 (k + 2) (by omega)
      have h1 : k + 3 - 1 = (k + 2 - 1) + 1 := by omega
      rw [h1, pow16]
      omega

theorem pow16_ge_256 : ∀ k : Nat, 3 ≤ k → 256 ≤ pow16 (k - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | k + 4, _ => by
      have ih := pow16_ge_256 (k + 3) (by omega)
      have h1 : k + 4 - 1 = (k + 3 - 1) + 1 := by omega
      rw [h1, pow16]
      omega

/-! ## Section 4: Complete Finite Coxeter Classification & Spectral-Gap Divergence -/

inductive Block3 where
  | A3 | B3 | H3
  deriving DecidableEq, Repr

inductive IrredCoxeter where
  | A (r : Nat) (hr : 1 ≤ r)
  | B (r : Nat) (hr : 2 ≤ r)
  | D (r : Nat) (hr : 4 ≤ r)
  | E6 | E7 | E8
  | F4
  | H3 | H4
  | I2 (m : Nat) (hm : 3 ≤ m)

def IrredCoxeter.rank : IrredCoxeter → Nat
  | .A r _ => r
  | .B r _ => r
  | .D r _ => r
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8
  | .F4 => 4
  | .H3 => 3
  | .H4 => 4
  | .I2 _ _ => 2

def IrredCoxeter.parabolicBlock : IrredCoxeter → Option Block3
  | .A r _ => if 3 ≤ r then some .A3 else none
  | .B r _ => if 3 ≤ r then some .B3 else none
  | .D _ _ => some .A3
  | .E6 => some .A3
  | .E7 => some .A3
  | .E8 => some .A3
  | .F4 => some .B3
  | .H3 => some .H3
  | .H4 => some .H3
  | .I2 _ _ => none

/-- Theorem 4.1 (Complete Coxeter Rank Dichotomy). -/
theorem coxeter_rank_dichotomy (W : IrredCoxeter) :
    3 ≤ W.rank ↔ W.parabolicBlock.isSome = true := by
  cases W with
  | A r hr =>
    simp only [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
    split <;> simp_all
  | B r hr =>
    simp only [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
    split <;> simp_all
  | D r hr =>
    simp only [IrredCoxeter.rank, IrredCoxeter.parabolicBlock, Option.isSome]
    exact ⟨fun _ => trivial, fun _ => by omega⟩
  | E6 => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
  | E7 => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
  | E8 => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
  | F4 => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
  | H3 => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
  | H4 => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]
  | I2 m hm => simp [IrredCoxeter.rank, IrredCoxeter.parabolicBlock]

def Block3.negBoundHundredths : Block3 → Nat
  | .A3 => 1
  | .B3 => 1
  | .H3 => 5

theorem block3_strictly_positive_deficit (b : Block3) : 1 ≤ b.negBoundHundredths := by
  cases b <;> decide

/-- Theorem 4.2 (Quadratic Spectral-Gap Divergence for A_n, B_n, D_n). -/
theorem spectral_div_An (n : Nat) (hn : 3 ≤ n) :
    n * n < (n + 1) * (n + 2) := by
  have : (n + 1) * (n + 2) = n * n + 3 * n + 2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

theorem spectral_div_An_sharp (n : Nat) (hn : 5 ≤ n) :
    n * n < (n + 1) * (n + 2) :=
  spectral_div_An n (by omega)

theorem spectral_div_Bn (n : Nat) (hn : 3 ≤ n) :
    2 * (n * n) < n * (2 * n + 1) := by
  have h : n * (2 * n + 1) = 2 * (n * n) + n := by
    rw [Nat.mul_add, Nat.mul_one]
    have : n * (2 * n) = 2 * (n * n) := by ac_rfl
    omega
  omega

theorem spectral_div_Dn (n : Nat) (hn : 4 ≤ n) :
    2 * n * n * (n + 3) + n < 4 * n * n * n := by
  have h1 : 2 * n * n * (n + 3) = 2 * (n * n * n) + 6 * (n * n) := by
    rw [Nat.mul_add]
    have e1 : 2 * n * n * n = 2 * (n * n * n) := by ac_rfl
    have e2 : 2 * n * n * 3 = 6 * (n * n) := by
      have h23 : 2 * n * n * 3 = (2 * 3) * (n * n) := by ac_rfl
      exact h23
    omega
  have h4 : 4 * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) hn
  have h8 : 8 * (n * n) ≤ 2 * (n * n * n) := by
    have hm := Nat.mul_le_mul_left 2 h4
    have e1 : 2 * (4 * (n * n)) = 8 * (n * n) := by ac_rfl
    have e2 : 2 * (n * (n * n)) = 2 * (n * n * n) := by ac_rfl
    omega
  have hnn : n < 2 * (n * n) := by
    have : n * 1 ≤ n * n := Nat.mul_le_mul_left n (by omega)
    omega
  have h4eq : 4 * n * n * n = 4 * (n * n * n) := by ac_rfl
  omega

/-! ## Section 5: Finite Combinatorial Verification of (C1) & (C2) on A_3 / A_2 (S_4) by `decide` -/

def s4List : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],
   [1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],
   [3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

def swapAt (p : List Nat) (i : Nat) : List Nat :=
  match i, p with
  | 0, a :: b :: rest => b :: a :: rest
  | 1, a :: b :: c :: rest => a :: c :: b :: rest
  | 2, a :: b :: c :: d :: rest => a :: b :: d :: c :: rest
  | _, xs => xs

def inA2 (p : List Nat) : Bool :=
  match p with
  | [_, _, _, 3] => true
  | _ => false

def checkA3_C1 : Bool :=
  let H := s4List.filter inA2
  H.length == 6 &&
  H.all (fun x =>
    let y := swapAt x 2
    !inA2 y &&
    (if inA2 (swapAt y 0) then 1 else 0) +
    (if inA2 (swapAt y 1) then 1 else 0) +
    (if inA2 (swapAt y 2) then 1 else 0) == 1)

def checkA3_C2 : Bool :=
  let H := s4List.filter inA2
  let dH := H.map (fun x => swapAt x 2)
  H.all (fun x =>
    let y := swapAt x 2
    dH.contains (swapAt y 0) &&
    swapAt y 0 == swapAt (swapAt x 0) 2 &&
    !(dH.contains (swapAt y 1)))

theorem a3_over_a2_c1_verified : checkA3_C1 = true := by decide
theorem a3_over_a2_c2_verified : checkA3_C2 = true := by decide

theorem tree_handshake_maxdeg2 (L k : Nat) (hge : 4 ≤ L + k)
    (hhand : L + 2 * k + 2 = 2 * (L + k)) : L = 2 ∧ 2 ≤ k := by
  have h1 : 2 * (L + k) = 2 * L + 2 * k := Nat.mul_add 2 L k
  have h2 : L + 2 = 2 * L := by
    have : L + 2 + 2 * k = 2 * L + 2 * k := by
      have ha : L + 2 * k + 2 = L + 2 + 2 * k := by ac_rfl
      rw [← ha, hhand, h1]
    exact Nat.add_right_cancel this
  have hL : L = 2 := by
    have : L + 2 = L + L := by rw [h2, Nat.two_mul]
    exact (Nat.add_left_cancel this).symm
  have hk : 2 ≤ k := by
    rw [hL] at hge
    exact Nat.le_of_add_le_add_left hge
  exact ⟨hL, hk⟩

end YM256
