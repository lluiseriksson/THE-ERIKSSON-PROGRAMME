/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6A0EJJC5YW96S8VN/
  Paper: Unconditional Resolution of the Grudka-Horodecki-Klobus-Pankowski Two-vs-Two Mutual Uncertainty Conjecture via Mixed-Norm Interpolation
  Source: papers/2026/12/6A/ARR-2026-6A0EJJC5YW96S8VN/src/lean/TwoVsTwoUncertainty/Basic.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
Exact algebraic certificates (pure `Init`, zero Mathlib, pure kernel proofs, standard axioms only)
supporting the unconditional all-dimension resolution of the
Grudka-Horodecki-Horodecki-Horodecki-Klobus-Pankowski (Phys. Rev. A 88, 032106, 2013)
two-vs-two mutual uncertainty conjecture.
-/

namespace TwoVsTwoUncertainty

private theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.lt_trichotomy z 0 with hlt | heq | hgt
  · have hpos : 0 < -z := by omega
    have hmul : 0 < (-z) * (-z) := Int.mul_pos hpos hpos
    rw [Int.neg_mul_neg] at hmul
    omega
  · subst heq; decide
  · have hmul : 0 < z * z := Int.mul_pos hgt hgt
    omega

private theorem sq_pos_of_ne_zero (z : Int) (hz : z ≠ 0) : 0 < z * z := by
  rcases Int.lt_trichotomy z 0 with hlt | heq | hgt
  · have hpos : 0 < -z := by omega
    have hmul : 0 < (-z) * (-z) := Int.mul_pos hpos hpos
    rw [Int.neg_mul_neg] at hmul
    exact hmul
  · exact absurd heq hz
  · exact Int.mul_pos hgt hgt

/-- Exact Pythagorean Gram-matrix numerator identity: if `a^2 + b^2 = c^2`, then
    `c^2 + 2*a*b = (a + b)^2` and `c^2 - 2*a*b = (a - b)^2`. -/
theorem pythagorean_gram_sum (a b c : Int) (h : a * a + b * b = c * c) :
    c * c + 2 * a * b = (a + b) * (a + b) := by
  have h1 : (a + b) * (a + b) = a * a + b * b + 2 * a * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
    have h2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    omega
  omega

theorem pythagorean_gram_diff (a b c : Int) (h : a * a + b * b = c * c) :
    c * c - 2 * a * b = (a - b) * (a - b) := by
  have h1 : (a - b) * (a - b) = a * a + b * b - 2 * a * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    have h2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    omega
  omega

/-- Exact 2x2 Gram matrix sum-of-squares operator-norm certificate over `Int`:
    for `G = [[c^2, 2ab], [2ab, c^2]]` with `a^2 + b^2 = c^2`,
    `(a+b)^2 (x^2 + y^2) - (c^2 x^2 + 4ab x y + c^2 y^2) = 2ab (x - y)^2`. -/
theorem gram_quadratic_sos (a b c x y : Int) (h : a * a + b * b = c * c) :
    (a + b) * (a + b) * (x * x + y * y) -
      (c * c * x * x + 4 * a * b * x * y + c * c * y * y) =
    2 * a * b * ((x - y) * (x - y)) := by
  have hsum : (a + b) * (a + b) = c * c + 2 * a * b := (pythagorean_gram_sum a b c h).symm
  rw [hsum, Int.add_mul, Int.mul_add, Int.mul_add]
  have hxy : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
    omega
  rw [hxy, Int.mul_add, Int.mul_sub]
  have p1 : c * c * x * x = c * c * (x * x) := Int.mul_assoc (c * c) x x
  have p2 : c * c * y * y = c * c * (y * y) := Int.mul_assoc (c * c) y y
  have p3 : 2 * a * b * (2 * (x * y)) = 4 * a * b * x * y := by
    calc 2 * a * b * (2 * (x * y))
        = ((2 * a * b) * 2) * (x * y) := (Int.mul_assoc (2 * a * b) 2 (x * y)).symm
      _ = (2 * (2 * a * b)) * (x * y) := by rw [Int.mul_comm (2 * a * b) 2]
      _ = (2 * (2 * (a * b))) * (x * y) := by rw [Int.mul_assoc 2 a b]
      _ = ((2 * 2) * (a * b)) * (x * y) := by rw [← Int.mul_assoc 2 2 (a * b)]
      _ = (4 * a * b) * (x * y) := by rw [Int.mul_assoc 4 a b]; rfl
      _ = 4 * a * b * x * y := (Int.mul_assoc (4 * a * b) x y).symm
  rw [p1, p2, p3]
  omega

/-- Nonnegativity of the quadratic-form residual when `a >= 0` and `b >= 0`. -/
theorem gram_quadratic_upper_bound (a b c x y : Int)
    (h : a * a + b * b = c * c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    c * c * x * x + 4 * a * b * x * y + c * c * y * y ≤
      (a + b) * (a + b) * (x * x + y * y) := by
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hab : 0 ≤ 2 * a * b := Int.mul_nonneg (Int.mul_nonneg (by decide) ha) hb
  have hprod : 0 ≤ 2 * a * b * ((x - y) * (x - y)) := Int.mul_nonneg hab hsq
  have heq := gram_quadratic_sos a b c x y h
  omega

/-- Exact Pythagorean family numerator separation identity for `d = m^2 + 1`:
    `(a + m*b)^2 - (a + b)^2 = (m - 1)*b*(2*a + (m + 1)*b)`. -/
theorem pythagorean_separation_identity (a b m : Int) :
    (a + m * b) * (a + m * b) - (a + b) * (a + b) =
    (m - 1) * b * (2 * a + (m + 1) * b) := by
  have h1 : (a + m * b) * (a + m * b) = a * a + 2 * (m * (a * b)) + (m * m) * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a * (m * b) = m * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a m, Int.mul_assoc]
    have t2 : m * b * a = m * (a * b) := by
      rw [Int.mul_assoc, Int.mul_comm b a]
    have t3 : m * b * (m * b) = (m * m) * (b * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b m b, Int.mul_comm b m, Int.mul_assoc m b b, ← Int.mul_assoc]
    rw [t1, t2, t3]; omega
  have h2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  have h3 : (m - 1) * b * (2 * a + (m + 1) * b) =
      2 * (m * (a * b)) - 2 * (a * b) + (m * m) * (b * b) - b * b := by
    rw [Int.mul_add]
    have t1 : (m - 1) * b * (2 * a) = 2 * (m * (a * b)) - 2 * (a * b) := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      have s1 : m * b * (2 * a) = 2 * (m * (a * b)) := by
        rw [Int.mul_comm (m * b) (2 * a), Int.mul_assoc, Int.mul_comm a (m * b),
            Int.mul_assoc, Int.mul_comm b a]
      have s2 : b * (2 * a) = 2 * (a * b) := by
        rw [Int.mul_comm b (2 * a), Int.mul_assoc, Int.mul_comm a b]
      rw [s1, s2]
    have t2 : (m - 1) * b * ((m + 1) * b) = (m * m) * (b * b) - b * b := by
      have s0 : (m - 1) * b * ((m + 1) * b) = ((m - 1) * (m + 1)) * (b * b) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b (m + 1) b, Int.mul_comm b (m + 1),
            Int.mul_assoc (m + 1) b b, ← Int.mul_assoc]
      have s1 : (m - 1) * (m + 1) = m * m - 1 := by
        rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      rw [s0, s1, Int.sub_mul, Int.one_mul]
    rw [t1, t2]; omega
  rw [h1, h2, h3]; omega

/-- Strict separation `c_op < c'_min` for every `d = m^2 + 1` with `m >= 2`
    and every positive `a, b > 0`. -/
theorem pythagorean_strict_separation (a b m : Int)
    (ha : 0 < a) (hb : 0 < b) (hm : 2 ≤ m) :
    (a + b) * (a + b) < (a + m * b) * (a + m * b) := by
  have h1 : 0 < m - 1 := by omega
  have h2 : 0 < (m - 1) * b := Int.mul_pos h1 hb
  have h3 : 0 < (m + 1) * b := Int.mul_pos (by omega) hb
  have h4 : 0 < 2 * a + (m + 1) * b := by omega
  have h5 : 0 < (m - 1) * b * (2 * a + (m + 1) * b) := Int.mul_pos h2 h4
  have hid := pythagorean_separation_identity a b m
  omega

/-- Non-triviality identity `c'_min < 1` for `d = m^2 + 1` and `a^2 + b^2 = c^2`:
    `(m^2 + 1) * c^2 - (a + m*b)^2 = (m*a - b)^2`. -/
theorem pythagorean_nontriviality_identity (a b c m : Int) (h : a * a + b * b = c * c) :
    (m * m + 1) * (c * c) - (a + m * b) * (a + m * b) = (m * a - b) * (m * a - b) := by
  rw [← h]
  have h1 : (m * m + 1) * (a * a + b * b) =
      (m * m) * (a * a) + (m * m) * (b * b) + a * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.one_mul]; omega
  have h2 : (a + m * b) * (a + m * b) = a * a + 2 * (m * (a * b)) + (m * m) * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a * (m * b) = m * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm a m, Int.mul_assoc]
    have t2 : m * b * a = m * (a * b) := by
      rw [Int.mul_assoc, Int.mul_comm b a]
    have t3 : m * b * (m * b) = (m * m) * (b * b) := by
      rw [Int.mul_assoc, ← Int.mul_assoc b m b, Int.mul_comm b m, Int.mul_assoc m b b, ← Int.mul_assoc]
    rw [t1, t2, t3]; omega
  have h3 : (m * a - b) * (m * a - b) = (m * m) * (a * a) - 2 * (m * (a * b)) + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : m * a * (m * a) = (m * m) * (a * a) := by
      rw [Int.mul_assoc, ← Int.mul_assoc a m a, Int.mul_comm a m, Int.mul_assoc m a a, ← Int.mul_assoc]
    have t2 : m * a * b = m * (a * b) := Int.mul_assoc m a b
    have t3 : b * (m * a) = m * (a * b) := by
      rw [Int.mul_comm b (m * a), Int.mul_assoc]
    rw [t1, t2, t3]; omega
  rw [h1, h2, h3]; omega

/-- Strict non-triviality `c'_min < 1` whenever `m * a ≠ b`. -/
theorem pythagorean_strict_nontriviality (a b c m : Int)
    (h : a * a + b * b = c * c) (hne : m * a ≠ b) :
    (a + m * b) * (a + m * b) < (m * m + 1) * (c * c) := by
  have hpos : 0 < (m * a - b) * (m * a - b) := sq_pos_of_ne_zero (m * a - b) (by omega)
  have hid := pythagorean_nontriviality_identity a b c m h
  omega

/-- Exact Fubini-Study / Lagrange identity over `Int`:
    `(c1*c2 + s1*s2)^2 + (s1*c2 - c1*s2)^2 = (c1^2 + s1^2)*(c2^2 + s2^2)`. -/
theorem fubini_study_lagrange_identity (c1 s1 c2 s2 : Int) :
    (c1 * c2 + s1 * s2) * (c1 * c2 + s1 * s2) +
      (s1 * c2 - c1 * s2) * (s1 * c2 - c1 * s2) =
    (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) := by
  have h1 : (c1 * c2 + s1 * s2) * (c1 * c2 + s1 * s2) =
      (c1 * c1) * (c2 * c2) + 2 * (c1 * c2 * s1 * s2) + (s1 * s1) * (s2 * s2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : c1 * c2 * (c1 * c2) = (c1 * c1) * (c2 * c2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c2 c1 c2, Int.mul_comm c2 c1, Int.mul_assoc c1 c2 c2, ← Int.mul_assoc]
    have t2 : s1 * s2 * (s1 * s2) = (s1 * s1) * (s2 * s2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc s2 s1 s2, Int.mul_comm s2 s1, Int.mul_assoc s1 s2 s2, ← Int.mul_assoc]
    have t3 : c1 * c2 * (s1 * s2) = c1 * c2 * s1 * s2 := (Int.mul_assoc (c1 * c2) s1 s2).symm
    have t4 : s1 * s2 * (c1 * c2) = c1 * c2 * s1 * s2 := by
      rw [Int.mul_comm (s1 * s2) (c1 * c2), t3]
    rw [t1, t2, t3, t4]; omega
  have h2 : (s1 * c2 - c1 * s2) * (s1 * c2 - c1 * s2) =
      (s1 * s1) * (c2 * c2) - 2 * (c1 * c2 * s1 * s2) + (c1 * c1) * (s2 * s2) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : s1 * c2 * (s1 * c2) = (s1 * s1) * (c2 * c2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c2 s1 c2, Int.mul_comm c2 s1, Int.mul_assoc s1 c2 c2, ← Int.mul_assoc]
    have t2 : c1 * s2 * (c1 * s2) = (c1 * c1) * (s2 * s2) := by
      rw [Int.mul_assoc, ← Int.mul_assoc s2 c1 s2, Int.mul_comm s2 c1, Int.mul_assoc c1 s2 s2, ← Int.mul_assoc]
    have t3 : s1 * c2 * (c1 * s2) = c1 * c2 * s1 * s2 := by
      calc s1 * c2 * (c1 * s2)
          = (s1 * c2 * c1) * s2 := (Int.mul_assoc (s1 * c2) c1 s2).symm
        _ = (c1 * (s1 * c2)) * s2 := by rw [Int.mul_comm (s1 * c2) c1]
        _ = (c1 * (c2 * s1)) * s2 := by rw [Int.mul_comm s1 c2]
        _ = (c1 * c2 * s1) * s2 := by rw [Int.mul_assoc c1 c2 s1]
    have t4 : c1 * s2 * (s1 * c2) = c1 * c2 * s1 * s2 := by
      rw [Int.mul_comm (c1 * s2) (s1 * c2), t3]
    rw [t1, t2, t3, t4]; omega
  have h3 : (c1 * c1 + s1 * s1) * (c2 * c2 + s2 * s2) =
      (c1 * c1) * (c2 * c2) + (c1 * c1) * (s2 * s2) +
      (s1 * s1) * (c2 * c2) + (s1 * s1) * (s2 * s2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  rw [h1, h2, h3]; omega

/-- Exact Arimoto-Renyi dual prefactor identity over `Int`:
    if `q1*p2 + q2*p1 = 2*p1*p2`, then `p1*(p2 - q2) = p2*(q1 - p1)`. -/
theorem arimoto_dual_prefactor_identity (p1 q1 p2 q2 : Int)
    (h : q1 * p2 + q2 * p1 = 2 * p1 * p2) :
    p1 * (p2 - q2) = p2 * (q1 - p1) := by
  rw [Int.mul_sub, Int.mul_sub]
  have t1 : p1 * q2 = q2 * p1 := Int.mul_comm p1 q2
  have t2 : p2 * q1 = q1 * p2 := Int.mul_comm p2 q1
  have t3 : p2 * p1 = p1 * p2 := Int.mul_comm p2 p1
  rw [t1, t2, t3]
  have h2 : 2 * p1 * p2 = 2 * (p1 * p2) := Int.mul_assoc 2 p1 p2
  omega

/-- Exact integer-squared irrational bracket for `d = 4`, `(a, b, c) = (4, 3, 5)`:
    `c_op = 49/100`, `c'_min = (43 + 24*sqrt(3))/100 in (845692/10^6, 845693/10^6)`. -/
theorem d4_c_prime_exact_bracket :
    (845692 - 430000 : Int) * (845692 - 430000) < (24 * 10000) * (24 * 10000) * 3 ∧
    (24 * 10000) * (24 * 10000) * 3 < (845693 - 430000) * (845693 - 430000) := by
  decide

/-- Concrete Table 1 Pythagorean checkpoints for `(a, b, c) = (4, 3, 5)` at
    `d = 2, 10, 26, 50, 82` (`m = 1, 3, 5, 7, 9`). -/
theorem table1_pythagorean_checkpoints :
    (4 + 3 : Int) * (4 + 3) = 49 ∧
    (4 + 3 * 3 : Int) * (4 + 3 * 3) = 169 ∧
    (4 + 5 * 3 : Int) * (4 + 5 * 3) = 361 ∧
    (4 + 7 * 3 : Int) * (4 + 7 * 3) = 625 ∧
    (4 + 9 * 3 : Int) * (4 + 9 * 3) = 961 := by
  decide

end TwoVsTwoUncertainty
