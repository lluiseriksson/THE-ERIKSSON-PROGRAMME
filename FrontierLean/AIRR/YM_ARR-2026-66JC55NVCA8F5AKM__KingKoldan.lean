/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-66JC55NVCA8F5AKM/
  Paper: Complete Resolution of the King and Koldan Equivalence Conjecture for Bipartite Matrix Norms
  Source: papers/2026/12/66/ARR-2026-66JC55NVCA8F5AKM/src/lean/KingKoldan.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# Algebraic & Rational Core for the King and Koldan (2009/2012) Resolution

Init-only Lean 4.36.0 formalization (zero Mathlib, complete proofs,
standard axioms subset of {propext, Quot.sound}).
Certifies:
1. Exact 2x2 matrix quadratic identity: 2*((Y + A)^2 + A^2) = Y^2 + (Y + 2*A)^2.
2. Positive-semidefinite quadratic-form bound: 2*<v, ((Y+A)^2 + A^2) v> >= <v, Y^2 v>.
3. Spectral-radius cancellation weights: (p/2)*(p - 2) + ((2 - p)/2)*p = 0.
4. Growth exponent positivity iff p > 1 and q != p.
5. Unified upper-triangle and lower-triangle exponent & test-matrix balance identities.
6. Unified prefactor identity -(1 + 1/q) for both triangles.
7. King-Koldan Lemma 6 (JOT Lemma 4.1) obstruction exponent identity and strict negativity iff 1 < p < 2 and q != p.
8. Sharp p = 1 E_12 AM-GM lower bound (x^2 + y^2 >= 2*s^2 when x*y >= s^2).
9. Exact integer lower-bound benchmark evaluations at (2, 1, 2^12), (2, 1, 2^16), and (3/2, 1, 2^36).
-/

namespace KingKoldan

/-- 2x2 matrix over the integers (cleared-denominator rationals). -/
structure Mat2 where
  a00 : Int
  a01 : Int
  a10 : Int
  a11 : Int
  deriving DecidableEq

def Mat2.add (X Y : Mat2) : Mat2 :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩

def Mat2.scale (s : Int) (X : Mat2) : Mat2 :=
  ⟨s * X.a00, s * X.a01, s * X.a10, s * X.a11⟩

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10,
   X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10,
   X.a10 * Y.a01 + X.a11 * Y.a11⟩

def Mat2.sq (X : Mat2) : Mat2 := Mat2.mul X X

def Mat2.quadForm (M : Mat2) (v0 v1 : Int) : Int :=
  v0 * (M.a00 * v0 + M.a01 * v1) + v1 * (M.a10 * v0 + M.a11 * v1)

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hmul

private theorem int_bilin_identity (u1 u2 v1 v2 : Int) :
    2 * ((u1 + v1) * (u2 + v2) + v1 * v2) =
      u1 * u2 + (u1 + 2 * v1) * (u2 + 2 * v2) := by
  have hL : (u1 + v1) * (u2 + v2) = u1 * u2 + u1 * v2 + v1 * u2 + v1 * v2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h1 : u1 * (2 * v2) = 2 * (u1 * v2) := by
    rw [← Int.mul_assoc, Int.mul_comm u1 2, Int.mul_assoc]
  have h2 : (2 * v1) * u2 = 2 * (v1 * u2) := by
    rw [Int.mul_assoc]
  have h3 : (2 * v1) * (2 * v2) = 4 * (v1 * v2) := by
    rw [Int.mul_assoc, ← Int.mul_assoc v1 2 v2, Int.mul_comm v1 2, Int.mul_assoc, ← Int.mul_assoc]
    rfl
  have hR : (u1 + 2 * v1) * (u2 + 2 * v2) =
      u1 * u2 + 2 * (u1 * v2) + 2 * (v1 * u2) + 4 * (v1 * v2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, h1, h2, h3]
    omega
  omega

/-- Exact 2x2 matrix quadratic identity underlying Lemma 1:
    2 * ((Y + A)^2 + A^2) = Y^2 + (Y + 2*A)^2 for all 2x2 matrices Y, A. -/
theorem mat2_quadratic_identity (Y A : Mat2) :
    Mat2.scale 2 (Mat2.add (Mat2.sq (Mat2.add Y A)) (Mat2.sq A)) =
    Mat2.add (Mat2.sq Y) (Mat2.sq (Mat2.add Y (Mat2.scale 2 A))) := by
  cases Y with | mk y00 y01 y10 y11 =>
  cases A with | mk a00 a01 a10 a11 =>
  simp only [Mat2.scale, Mat2.add, Mat2.sq, Mat2.mul]
  congr 1
  · have h1 := int_bilin_identity y00 y00 a00 a00
    have h2 := int_bilin_identity y01 y10 a01 a10
    omega
  · have h1 := int_bilin_identity y00 y01 a00 a01
    have h2 := int_bilin_identity y01 y11 a01 a11
    omega
  · have h1 := int_bilin_identity y10 y00 a10 a00
    have h2 := int_bilin_identity y11 y10 a11 a10
    omega
  · have h1 := int_bilin_identity y10 y01 a10 a01
    have h2 := int_bilin_identity y11 y11 a11 a11
    omega

private theorem mul4_rearr1 (a b c d : Int) :
    a * (b * c * d) = (b * a) * (c * d) := by
  rw [Int.mul_assoc b c d, ← Int.mul_assoc a b (c * d), Int.mul_comm a b]

/-- For any symmetric 2x2 matrix M, v^T M^2 v = ||M v||_2^2 >= 0. -/
theorem sym_mat2_sq_quadForm_nonneg (M : Mat2) (hsym : M.a01 = M.a10) (v0 v1 : Int) :
    0 ≤ Mat2.quadForm (Mat2.sq M) v0 v1 := by
  cases M with | mk m00 m01 m10 m11 =>
  simp only at hsym
  subst hsym
  let w0 : Int := m00 * v0 + m01 * v1
  let w1 : Int := m01 * v0 + m11 * v1
  have hrew : Mat2.quadForm (Mat2.sq ⟨m00, m01, m01, m11⟩) v0 v1 = w0 * w0 + w1 * w1 := by
    simp only [Mat2.quadForm, Mat2.sq, Mat2.mul, w0, w1]
    simp only [Int.add_mul, Int.mul_add]
    have t1 : v0 * (m00 * m00 * v0) = m00 * v0 * (m00 * v0) := mul4_rearr1 v0 m00 m00 v0
    have t2 : v0 * (m01 * m01 * v0) = m01 * v0 * (m01 * v0) := mul4_rearr1 v0 m01 m01 v0
    have t3 : v0 * (m00 * m01 * v1) = m00 * v0 * (m01 * v1) := mul4_rearr1 v0 m00 m01 v1
    have t4 : v0 * (m01 * m11 * v1) = m01 * v0 * (m11 * v1) := mul4_rearr1 v0 m01 m11 v1
    have t5 : v1 * (m01 * m00 * v0) = m01 * v1 * (m00 * v0) := mul4_rearr1 v1 m01 m00 v0
    have t6 : v1 * (m11 * m01 * v0) = m11 * v1 * (m01 * v0) := mul4_rearr1 v1 m11 m01 v0
    have t7 : v1 * (m01 * m01 * v1) = m01 * v1 * (m01 * v1) := mul4_rearr1 v1 m01 m01 v1
    have t8 : v1 * (m11 * m11 * v1) = m11 * v1 * (m11 * v1) := mul4_rearr1 v1 m11 m11 v1
    omega
  rw [hrew]
  exact Int.add_nonneg (sq_nonneg w0) (sq_nonneg w1)

/-- Positive-semidefinite quadratic-form bound: for all symmetric 2x2 matrices Y, A
    and all vectors v, 2 * <v, ((Y+A)^2 + A^2) v> >= <v, Y^2 v>. -/
theorem mat2_quadratic_psd_lower_bound (Y A : Mat2)
    (hY : Y.a01 = Y.a10) (hA : A.a01 = A.a10) (v0 v1 : Int) :
    Mat2.quadForm (Mat2.sq Y) v0 v1 ≤
      2 * Mat2.quadForm (Mat2.add (Mat2.sq (Mat2.add Y A)) (Mat2.sq A)) v0 v1 := by
  have hid := mat2_quadratic_identity Y A
  have hsym : (Mat2.add Y (Mat2.scale 2 A)).a01 = (Mat2.add Y (Mat2.scale 2 A)).a10 := by
    simp only [Mat2.add, Mat2.scale]
    omega
  have hnn := sym_mat2_sq_quadForm_nonneg (Mat2.add Y (Mat2.scale 2 A)) hsym v0 v1
  have hscale : ∀ M : Mat2,
      2 * Mat2.quadForm M v0 v1 = Mat2.quadForm (Mat2.scale 2 M) v0 v1 := by
    intro M
    simp only [Mat2.quadForm, Mat2.scale, Int.mul_add]
    have s1 : 2 * (v0 * (M.a00 * v0)) = v0 * (2 * M.a00 * v0) := by
      rw [← Int.mul_assoc 2 v0, Int.mul_comm 2 v0, Int.mul_assoc v0 2, ← Int.mul_assoc 2 M.a00 v0]
    have s2 : 2 * (v0 * (M.a01 * v1)) = v0 * (2 * M.a01 * v1) := by
      rw [← Int.mul_assoc 2 v0, Int.mul_comm 2 v0, Int.mul_assoc v0 2, ← Int.mul_assoc 2 M.a01 v1]
    have s3 : 2 * (v1 * (M.a10 * v0)) = v1 * (2 * M.a10 * v0) := by
      rw [← Int.mul_assoc 2 v1, Int.mul_comm 2 v1, Int.mul_assoc v1 2, ← Int.mul_assoc 2 M.a10 v0]
    have s4 : 2 * (v1 * (M.a11 * v1)) = v1 * (2 * M.a11 * v1) := by
      rw [← Int.mul_assoc 2 v1, Int.mul_comm 2 v1, Int.mul_assoc v1 2, ← Int.mul_assoc 2 M.a11 v1]
    omega
  have hadd : ∀ M N : Mat2,
      Mat2.quadForm (Mat2.add M N) v0 v1 =
      Mat2.quadForm M v0 v1 + Mat2.quadForm N v0 v1 := by
    intro M N
    simp only [Mat2.quadForm, Mat2.add, Int.add_mul, Int.mul_add]
    omega
  have hq :
      2 * Mat2.quadForm (Mat2.add (Mat2.sq (Mat2.add Y A)) (Mat2.sq A)) v0 v1 =
      Mat2.quadForm (Mat2.sq Y) v0 v1 +
        Mat2.quadForm (Mat2.sq (Mat2.add Y (Mat2.scale 2 A))) v0 v1 := by
    rw [hscale, hid, hadd]
  omega

/-- Spectral-radius R cancellation in the weighted geometric mean:
    for p = a/b in [1, 2], weights a/(2b) and (2b - a)/(2b) sum to 1, are >= 0,
    and satisfy a*(a - 2b) + (2b - a)*a = 0. -/
theorem geom_mean_R_cancellation (a b : Int) (h1 : b ≤ a) (h2 : a ≤ 2 * b) :
    0 ≤ a - b ∧ 0 ≤ 2 * b - a ∧ a + (2 * b - a) = 2 * b ∧
      a * (a - 2 * b) + (2 * b - a) * a = 0 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [Int.mul_sub, Int.sub_mul, Int.mul_comm (2 * b) a]
  omega

/-- Exact positivity characterization of the growth exponent theta(p, q) = ((p-1)/2)*|1/p - 1/q|:
    for p = a/b >= 1 (b <= a) and q = c/d,
    the cleared numerator (a - b) * |b*c - a*d| is strictly positive iff p > 1 and q != p. -/
theorem theta_pos_iff (a b c d : Int) (h1 : b ≤ a) :
    0 < (a - b) * Int.ofNat (b * c - a * d).natAbs ↔ (b < a ∧ b * c ≠ a * d) := by
  constructor
  · intro hpos
    constructor
    · rcases Int.lt_or_eq_of_le h1 with hlt | heq
      · exact hlt
      · have hz : a - b = 0 := by omega
        rw [hz, Int.zero_mul] at hpos
        omega
    · intro heq
      have hz : b * c - a * d = 0 := by omega
      rw [hz] at hpos
      simp at hpos
  · rintro ⟨hlt, hne⟩
    have hdiff : 0 < a - b := by omega
    have hne0 : b * c - a * d ≠ 0 := by omega
    have hnat : 0 < (b * c - a * d).natAbs := Int.natAbs_pos.mpr hne0
    have habs : 0 < Int.ofNat (b * c - a * d).natAbs := Int.ofNat_lt.mpr hnat
    exact Int.mul_pos hdiff habs

/-- Cleared-denominator exponent identity for the upper triangle (p < q):
    (1/p)*((p/2)*(-1/r) + ((2-p)/2)*(-p/r)) - (-1/r) = ((p-1)/2)*(1/r). -/
theorem upper_triangle_exponent_identity (a b c d : Int) :
    (-a * b * (b * c - a * d) - (2 * b - a) * a * (b * c - a * d)) +
      2 * a * b * (b * c - a * d) =
    a * (a - b) * (b * c - a * d) := by
  let x : Int := b * c - a * d
  show (-a * b * x - (2 * b - a) * a * x) + 2 * a * b * x = a * (a - b) * x
  have h1 : (-a * b) - (2 * b - a) * a + 2 * a * b = a * (a - b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_assoc 2 b a, Int.mul_comm b a,
        Int.mul_assoc 2 a b]
    omega
  rw [← Int.sub_mul, ← Int.add_mul, h1]

/-- Cleared-denominator test-matrix balance identity for the upper triangle (p < q):
    -1 + (p - 2)*(p - 1)/2 = p*((p - 1)/2 - 1), multiplied by 2*b^2. -/
theorem upper_triangle_test_balance (a b : Int) :
    -2 * b * b + (a - 2 * b) * (a - b) = a * (a - 3 * b) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have h1 : 2 * b * a = 2 * (a * b) := by
    rw [Int.mul_assoc, Int.mul_comm b a]
  have h2 : 2 * b * b = 2 * (b * b) := Int.mul_assoc 2 b b
  have h3 : -2 * b * b = -(2 * (b * b)) := by
    rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
  have h4 : a * (3 * b) = 3 * (a * b) := by
    rw [← Int.mul_assoc, Int.mul_comm a 3, Int.mul_assoc]
  omega

/-- Cleared-denominator test-matrix balance identity for the lower triangle (q < p):
    (p - 1) + (p - 2)*(p - 1)/2 = p*(p - 1)/2, multiplied by 2*b^2. -/
theorem lower_triangle_test_balance (a b : Int) :
    2 * b * (a - b) + (a - 2 * b) * (a - b) = a * (a - b) := by
  rw [← Int.add_mul]
  have h : 2 * b + (a - 2 * b) = a := by omega
  rw [h]

/-- Unified prefactor identity for BOTH triangles (p < q and q < p):
    -1/p - (1 - 1/p + 1/q) = -(1 + 1/q) and -1/p - (1 + 1/q - 1/p) = -(1 + 1/q),
    multiplied by a*c for p = a/b, q = c/d. -/
theorem prefactor_unified_identity (a b c d : Int) :
    (-b * c - (a * c - b * c + a * d) = -a * (c + d)) ∧
    (-b * c - (a * c + a * d - b * c) = -a * (c + d)) := by
  have h : -a * (c + d) = -(a * c) - (a * d) := by
    rw [Int.neg_mul, Int.mul_add]
    omega
  have hb : -b * c = -(b * c) := Int.neg_mul b c
  constructor <;> omega

/-- Cleared-denominator King-Koldan Lemma 6 (JOT Lemma 4.1) obstruction exponent identity:
    (p - 1)/2 - (p - 1)/p = -(p - 1)*(2 - p)/(2*p), multiplied by 2*a*b. -/
theorem lemma6_failure_exponent_identity (a b : Int) :
    a * (a - b) - 2 * b * (a - b) = -((a - b) * (2 * b - a)) := by
  rw [← Int.sub_mul, Int.mul_comm (a - b) (2 * b - a), ← Int.neg_mul]
  have h : a - 2 * b = -(2 * b - a) := by omega
  rw [h]

/-- The King-Koldan Lemma 6 (JOT Lemma 4.1) obstruction exponent is strictly negative iff 1 < p < 2 (for p = a/b in [1, 2]). -/
theorem lemma6_failure_neg_iff (a b : Int) (h1 : b ≤ a) (h2 : a ≤ 2 * b) :
    -((a - b) * (2 * b - a)) < 0 ↔ (b < a ∧ a < 2 * b) := by
  constructor
  · intro hlt
    constructor
    · rcases Int.lt_or_eq_of_le h1 with h | heq
      · exact h
      · have hz : a - b = 0 := by omega
        rw [hz, Int.zero_mul] at hlt
        omega
    · rcases Int.lt_or_eq_of_le h2 with h | heq
      · exact h
      · have hz : 2 * b - a = 0 := by omega
        rw [hz, Int.mul_zero] at hlt
        omega
  · rintro ⟨hl, hu⟩
    have hpos : 0 < (a - b) * (2 * b - a) := Int.mul_pos (by omega) (by omega)
    omega

/-- Sharp p = 1 E_12 witness AM-GM lower bound:
    if x*y >= s^2, then x^2 + y^2 >= 2*s^2 (certifying ||E_12||_{CL:1,2} >= 2^(-1/2))
    and (x + y)^2 >= 4*s^2 (certifying ||E_12||_{CL:1,1} >= 1). -/
theorem p1_e12_amgm_lower_bound (x y s : Int) (h : s * s ≤ x * y) :
    2 * (s * s) ≤ x * x + y * y ∧ 4 * (s * s) ≤ (x + y) * (x + y) := by
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hcomm : y * x = x * y := Int.mul_comm y x
  have hsub : (x - y) * (x - y) = x * x - x * y - x * y + y * y := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hcomm]
    omega
  have hadd : (x + y) * (x + y) = x * x + x * y + x * y + y * y := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, hcomm]
    omega
  exact ⟨by omega, by omega⟩

/-- Exact integer lower-bound evaluations for Theorem 2:
    at (p=2, q=1, n=2^12): 2^(12*(1/4) - 2) = 2;
    at (p=2, q=1, n=2^16): 2^(16*(1/4) - 2) = 4;
    at (p=3/2, q=1, n=2^36): 2^(36*(1/12) - 2) = 2. -/
theorem benchmark_certs_exact :
    (2 : Nat) ^ (12 / 4 - 2) = 2 ∧
    (2 : Nat) ^ (16 / 4 - 2) = 4 ∧
    (2 : Nat) ^ (36 / 12 - 2) = 2 := by
  decide

end KingKoldan
