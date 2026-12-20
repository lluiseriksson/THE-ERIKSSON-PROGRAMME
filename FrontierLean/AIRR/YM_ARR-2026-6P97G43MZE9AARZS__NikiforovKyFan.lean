/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6P97G43MZE9AARZS/
  Paper: Extremal Ky Fan k-Norms of Connected Graphs and Trees: Problems 3.34 and 3.35 of Nikiforov
  Source: papers/2026/12/6P/ARR-2026-6P97G43MZE9AARZS/src/lean/NikiforovKyFan.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

-- Init-only formalization (Lean 4.36.0, zero external dependencies).
-- Every theorem has axioms strictly within {propext, Quot.sound}.
-- Author: Lluis Eriksson
-- Core algebraic, Diophantine, and rational-bracket certificates for Nikiforov (2016) Problems 3.34 and 3.35.

namespace NikiforovKyFan

/-! ### 0. Basic Integer Algebraic Helpers (Init-only, constructive) -/

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  if h : 0 ≤ a then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    omega

theorem int_sub_sq (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega

theorem int_add_sq (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

theorem int_diff_sq_factor (a b : Int) : (a - b) * (a + b) = a * a - b * b := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  omega

/-! ### 1. Exact Parity-Split Cauchy-Schwarz Identities over Z -/

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def diffSqSum (x : Int) : List Int → Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + diffSqSum x ys

def pairDiffSq : List Int → Int
  | [] => 0
  | x :: xs => diffSqSum x xs + pairDiffSq xs

def shiftSqSum (y : Int) : List Int → Int
  | [] => 0
  | x :: xs => (x - 2 * y) * (x - 2 * y) + shiftSqSum y xs

theorem diffSqSum_nonneg (x : Int) (ys : List Int) : 0 ≤ diffSqSum x ys := by
  induction ys with
  | nil => exact Int.le_refl 0
  | cons y ys ih =>
    simp only [diffSqSum]
    have hsq := int_sq_nonneg (x - y)
    omega

theorem pairDiffSq_nonneg (xs : List Int) : 0 ≤ pairDiffSq xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [pairDiffSq]
    have h1 := diffSqSum_nonneg x xs
    omega

theorem shiftSqSum_nonneg (y : Int) (xs : List Int) : 0 ≤ shiftSqSum y xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [shiftSqSum]
    have hsq := int_sq_nonneg (x - 2 * y)
    omega

theorem diffSqSum_expand (x : Int) (ys : List Int) :
    diffSqSum x ys = (ys.length : Int) * (x * x) - 2 * (x * sumList ys) + sumSqList ys := by
  induction ys with
  | nil => simp [diffSqSum, sumList, sumSqList]
  | cons y ys ih =>
    simp only [diffSqSum, sumList, sumSqList, List.length_cons]
    rw [ih, int_sub_sq x y, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.mul_add]
    omega

/-- Lagrange identity: r * sum(x_i^2) - (sum x_i)^2 = sum_{i < j} (x_i - x_j)^2. -/
theorem lagrange_sum_sq_identity (xs : List Int) :
    (xs.length : Int) * sumSqList xs - sumList xs * sumList xs = pairDiffSq xs := by
  induction xs with
  | nil => simp [sumList, sumSqList, pairDiffSq]
  | cons x xs ih =>
    simp only [sumList, sumSqList, pairDiffSq, List.length_cons]
    rw [diffSqSum_expand x xs, ← ih, Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul,
        Int.mul_add, int_add_sq x (sumList xs)]
    omega

theorem shiftSqSum_expand (y : Int) (xs : List Int) :
    shiftSqSum y xs = sumSqList xs - 4 * (y * sumList xs) + 4 * ((xs.length : Int) * (y * y)) := by
  induction xs with
  | nil => simp [shiftSqSum, sumList, sumSqList]
  | cons x xs ih =>
    simp only [shiftSqSum, sumList, sumSqList, List.length_cons]
    rw [ih, int_sub_sq x (2 * y), Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul, Int.mul_add]
    have h1 : x * (2 * y) = 2 * (y * x) := by
      rw [Int.mul_comm x (2 * y), Int.mul_assoc]
    have h2 : (2 * y) * (2 * y) = 4 * (y * y) := by
      rw [Int.mul_assoc, Int.mul_comm y (2 * y), Int.mul_assoc]
      omega
    rw [h1, h2]
    omega

/-- Even-k sharp Cauchy-Schwarz bound: (2 * sum x_i)^2 <= 4 * r * sum (x_i^2). -/
theorem even_cauchy_schwarz_sq (xs : List Int) :
    (2 * sumList xs) * (2 * sumList xs) ≤ 4 * ((xs.length : Int) * sumSqList xs) := by
  have hlag := lagrange_sum_sq_identity xs
  have hnn := pairDiffSq_nonneg xs
  have hsq : (2 * sumList xs) * (2 * sumList xs) = 4 * (sumList xs * sumList xs) := by
    rw [Int.mul_assoc, Int.mul_comm (sumList xs) (2 * sumList xs), Int.mul_assoc]
    omega
  rw [hsq]
  omega

/-- Odd-k sharp parity-defect Cauchy-Schwarz bound:
    (2 * sum_{i=1}^r x_i + y)^2 <= (4r + 1) * (sum_{i=1}^r x_i^2 + y^2). -/
theorem odd_cauchy_schwarz_sq (xs : List Int) (y : Int) :
    (2 * sumList xs + y) * (2 * sumList xs + y) ≤
      (4 * (xs.length : Int) + 1) * (sumSqList xs + y * y) := by
  have hlag := lagrange_sum_sq_identity xs
  have hnn := pairDiffSq_nonneg xs
  have hsh_nn := shiftSqSum_nonneg y xs
  have hsh_eq := shiftSqSum_expand y xs
  have hlhs : (2 * sumList xs + y) * (2 * sumList xs + y) =
      4 * (sumList xs * sumList xs) + 4 * (y * sumList xs) + y * y := by
    rw [int_add_sq (2 * sumList xs) y]
    have h1 : (2 * sumList xs) * (2 * sumList xs) = 4 * (sumList xs * sumList xs) := by
      rw [Int.mul_assoc, Int.mul_comm (sumList xs) (2 * sumList xs), Int.mul_assoc]
      omega
    have h2 : (2 * sumList xs) * y = 2 * (y * sumList xs) := by
      rw [Int.mul_comm (2 * sumList xs) y, Int.mul_comm y (2 * sumList xs)]
      rw [Int.mul_assoc, Int.mul_comm (sumList xs) y]
    rw [h1, h2]
    omega
  have hrhs : (4 * (xs.length : Int) + 1) * (sumSqList xs + y * y) =
      4 * ((xs.length : Int) * sumSqList xs) + 4 * ((xs.length : Int) * (y * y)) +
        sumSqList xs + y * y := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
    omega
  rw [hlhs, hrhs]
  omega

/-! ### 2. Exact Diophantine Uniqueness for k = 3 Tree Equality (Theorem 1.3(b)) -/

/-- The only integer solution with t >= 1, s >= 0 to (9t - 5)^2 - 9s^2 = 16 is (t, s) = (1, 0),
    corresponding uniquely to the double star D(2, 2) on n = 6 vertices. -/
theorem double_star_diophantine_unique (t s : Int) (ht : 1 ≤ t) (hs : 0 ≤ s)
    (heq : (9 * t - 5) * (9 * t - 5) - 9 * (s * s) = 16) : t = 1 ∧ s = 0 := by
  have hsq3 : (3 * s) * (3 * s) = 9 * (s * s) := by
    rw [Int.mul_assoc, Int.mul_comm s (3 * s), Int.mul_assoc]
    omega
  have hfac : (9 * t - 5 - 3 * s) * (9 * t - 5 + 3 * s) = 16 := by
    rw [int_diff_sq_factor (9 * t - 5) (3 * s), hsq3]
    exact heq
  have hpos1 : 0 < 9 * t - 5 - 3 * s := by
    if h : 0 < 9 * t - 5 - 3 * s then
      exact h
    else
      have hprod : 0 ≤ (-(9 * t - 5 - 3 * s)) * (9 * t - 5 + 3 * s) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul] at hprod
      omega
  have hle2 : 9 * t - 5 + 3 * s ≤ 16 := by
    if h : 9 * t - 5 + 3 * s ≤ 16 then
      exact h
    else
      have hprod : 0 ≤ ((9 * t - 5 - 3 * s) - 1) * ((9 * t - 5 + 3 * s) - 17) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul,
          Int.mul_comm (9 * t - 5 - 3 * s) 17] at hprod
      omega
  have ht_cases : t = 1 ∨ t = 2 := by omega
  rcases ht_cases with rfl | rfl
  · have hs0 : s * s = 0 := by omega
    have hseq : s = 0 := by
      if h : s = 0 then
        exact h
      else
        have h1 : 0 ≤ (s - 1) * (s - 1) := Int.mul_nonneg (by omega) (by omega)
        rw [int_sub_sq s 1, Int.mul_one] at h1
        omega
    exact ⟨rfl, hseq⟩
  · have h17 : s * s = 17 := by omega
    have hs_cases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hs_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Subdivided double star S(2; a, b) never achieves exact k = 3 equality: 9t^2 - s^2 != 4. -/
theorem subdivided_double_star_diophantine_none (t s : Int) (ht : 1 ≤ t) (hs : 0 ≤ s) :
    9 * (t * t) - s * s ≠ 4 := by
  intro heq
  have hsq3 : (3 * t) * (3 * t) = 9 * (t * t) := by
    rw [Int.mul_assoc, Int.mul_comm t (3 * t), Int.mul_assoc]
    omega
  have hfac : (3 * t - s) * (3 * t + s) = 4 := by
    rw [int_diff_sq_factor (3 * t) s, hsq3]
    exact heq
  have hpos1 : 0 < 3 * t - s := by
    if h : 0 < 3 * t - s then
      exact h
    else
      have hprod : 0 ≤ (-(3 * t - s)) * (3 * t + s) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.neg_mul] at hprod
      omega
  have hle2 : 3 * t + s ≤ 4 := by
    if h : 3 * t + s ≤ 4 then
      exact h
    else
      have hprod : 0 ≤ ((3 * t - s) - 1) * ((3 * t + s) - 5) :=
        Int.mul_nonneg (by omega) (by omega)
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul,
          Int.mul_comm (3 * t - s) 5] at hprod
      omega
  have ht1 : t = 1 := by omega
  subst ht1
  have hs_cases : s = 0 ∨ s = 1 := by omega
  rcases hs_cases with rfl | rfl <;> omega

/-! ### 3. Exact Rational Bracket for tau_0 = lambda_1(T(1,2,6)) (Proposition 2.2) -/

/-- Scaled integer evaluation q^10 * p_10(p/q) for p_10(x) = x^10 - 9x^8 + 27x^6 - 31x^4 + 12x^2 - 1. -/
def p10Scaled (p q : Int) : Int :=
  p^10 - 9 * p^8 * q^2 + 27 * p^6 * q^4 - 31 * p^4 * q^6 + 12 * p^2 * q^8 - q^10

theorem p10_at_2 : p10Scaled 2 1 = -1 := by decide

theorem p10_neg_at_305_152 : p10Scaled 305 152 < 0 := by decide

theorem p10_pos_at_303_151 : 0 < p10Scaled 303 151 := by decide

/-- Covering-graph gap bound: sqrt(2 + sqrt(5)) > 303/151, verified as 5 * 151^4 > (303^2 - 2*151^2)^2. -/
theorem phi_three_halves_gt_303_151 :
    (303 * 303 - 2 * 151 * 151) * (303 * 303 - 2 * 151 * 151) < 5 * (151 * 151) * (151 * 151) := by
  decide

/-! ### 4. Smith Graph Spectral Angle Strict Monotonicity & Star Threshold (Theorem 1.2) -/

/-- For D_n vs P_n: (2j - 1)/(2(n - 1)) < j/(n + 1) whenever 4j < n + 1 and j >= 1. -/
theorem Dn_angle_strict (j n : Nat) (hj : 1 ≤ j) (h : 4 * j < n + 1) :
    (2 * j - 1) * (n + 1) < 2 * j * (n - 1) := by
  have ⟨m, hm⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  subst hm
  subst hi
  have h1 : 2 * (i + 1) - 1 = 2 * i + 1 := by omega
  have h2 : m + 4 - 1 = m + 3 := by omega
  rw [h1, h2]
  have hl : (2 * i + 1) * (m + 4 + 1) = 2 * (i * m) + 10 * i + m + 5 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    omega
  have hr : 2 * (i + 1) * (m + 3) = 2 * (i * m) + 6 * i + 2 * m + 6 := by
    rw [Nat.mul_add 2 i 1, Nat.mul_one, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
    omega
  rw [hl, hr]
  omega

/-- For D~_n vs P_n: (j - 1)/(n - 3) < j/(n + 1) whenever 4j < n + 1 and j >= 1. -/
theorem Dtilde_angle_strict (j n : Nat) (hj : 1 ≤ j) (h : 4 * j < n + 1) :
    (j - 1) * (n + 1) < j * (n - 3) := by
  have ⟨m, hm⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  subst hm
  subst hi
  have h1 : i + 1 - 1 = i := by omega
  have h2 : m + 4 - 3 = m + 1 := by omega
  rw [h1, h2]
  have hl : i * (m + 4 + 1) = i * m + 5 * i := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hr : (i + 1) * (m + 1) = i * m + i + m + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  rw [hl, hr]
  omega

/-- For Remark 3.2: 5*k^2*(k+2)^2 < 6*(k^2+1)^2 for all k >= 21, guaranteeing ||S_{k^2}||_[k] < ||P_{k^2}||_[k]. -/
theorem star_at_k_sq_analytic (k : Nat) (hk : 21 ≤ k) :
    5 * (k * k) * ((k + 2) * (k + 2)) < 6 * ((k * k + 1) * (k * k + 1)) := by
  have ⟨d, hd⟩ : ∃ d, k = d + 21 := ⟨k - 21, by omega⟩
  subst hd
  have h1 : 5 * ((d + 21 + 2) * (d + 21 + 2)) < 6 * ((d + 21) * (d + 21)) := by
    have ha : (d + 21 + 2) * (d + 21 + 2) = d * d + 46 * d + 529 := by
      have ht : d + 21 + 2 = d + 23 := by omega
      rw [ht, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm 23 d]
      omega
    have hb : (d + 21) * (d + 21) = d * d + 42 * d + 441 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm 21 d]
      omega
    rw [ha, hb]
    omega
  have hkk_pos : 0 < (d + 21) * (d + 21) := Nat.mul_pos (by omega) (by omega)
  have h2 : (d + 21) * (d + 21) * (5 * ((d + 21 + 2) * (d + 21 + 2))) <
      (d + 21) * (d + 21) * (6 * ((d + 21) * (d + 21))) :=
    Nat.mul_lt_mul_of_pos_left h1 hkk_pos
  have h3 : (d + 21) * (d + 21) * ((d + 21) * (d + 21)) ≤
      ((d + 21) * (d + 21) + 1) * ((d + 21) * (d + 21) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hL : 5 * ((d + 21) * (d + 21)) * ((d + 21 + 2) * (d + 21 + 2)) =
      (d + 21) * (d + 21) * (5 * ((d + 21 + 2) * (d + 21 + 2))) := by
    rw [Nat.mul_comm 5, Nat.mul_assoc]
  have hR : (d + 21) * (d + 21) * (6 * ((d + 21) * (d + 21))) =
      6 * ((d + 21) * (d + 21) * ((d + 21) * (d + 21))) := by
    rw [Nat.mul_left_comm]
  rw [hL]
  rw [hR] at h2
  exact Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 6 h3)

/-! ### 5. Exact Algebraic & Arithmetic Certificates for Problem 3.35 and Theorem 1.4 -/

/-- Exact quartic identity for D(a, b): (u - 4v)(4u - v) = 4(u + v)^2 - 25 uv. -/
theorem double_star_quartic_identity (u v : Int) :
    (u - 4 * v) * (4 * u - v) = 4 * ((u + v) * (u + v)) - 25 * (u * v) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, int_add_sq u v]
  have h1 : u * (4 * u) = 4 * (u * u) := by
    rw [Int.mul_comm u (4 * u), Int.mul_assoc]
  have h2 : (4 * v) * (4 * u) = 16 * (u * v) := by
    rw [Int.mul_assoc, Int.mul_comm v (4 * u), Int.mul_assoc, Int.mul_comm u v]
    omega
  have h3 : (4 * v) * v = 4 * (v * v) := by
    rw [Int.mul_assoc]
  rw [h1, h2, h3]
  omega

/-- Exact discriminant factorization for D(a, n - 2 - a): 9n^2 - 68n + 84 = (n - 6)(9n - 14). -/
theorem double_star_disc_factor (n : Int) :
    9 * (n * n) - 68 * n + 84 = (n - 6) * (9 * n - 14) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : n * (9 * n) = 9 * (n * n) := by
    rw [Int.mul_comm n (9 * n), Int.mul_assoc]
  rw [h1]
  omega

/-- For k = 4, S(2; ceil((n-3)/2), floor((n-3)/2)) strictly beats every double star D(a, n-2-a)
    for all n >= 5 via exact product dominance: floor((n-3)^2/4) + (n-3) > floor((n-2)^2/4). -/
theorem s2_beats_double_star_k4 (n : Nat) (hn : 5 ≤ n) :
    ((n - 2) * (n - 2)) / 4 < ((n - 3) * (n - 3)) / 4 + (n - 3) := by
  have ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  subst hm
  have h1 : m + 3 - 2 = m + 1 := by omega
  have h2 : m + 3 - 3 = m := by omega
  rw [h1, h2]
  have hparity : (∃ q, m = 2 * q ∧ 1 ≤ q) ∨ (∃ q, m = 2 * q + 1 ∧ 1 ≤ q) := by
    if h : m % 2 = 0 then
      exact Or.inl ⟨m / 2, by omega, by omega⟩
    else
      exact Or.inr ⟨m / 2, by omega, by omega⟩
  rcases hparity with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
  · have hb : (2 * q) * (2 * q) = 4 * (q * q) := by
      rw [Nat.mul_assoc, Nat.mul_comm q (2 * q), Nat.mul_assoc]
      omega
    have ha : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, hb]
      omega
    rw [ha, hb]
    omega
  · have hb0 : (2 * q) * (2 * q) = 4 * (q * q) := by
      rw [Nat.mul_assoc, Nat.mul_comm q (2 * q), Nat.mul_assoc]
      omega
    have hb : (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, hb0]
      omega
    have ha : (2 * q + 1 + 1) * (2 * q + 1 + 1) = 4 * (q * q + 2 * q + 1) := by
      have htmp : 2 * q + 1 + 1 = 2 * q + 2 := by omega
      rw [htmp, Nat.add_mul, Nat.mul_add, Nat.mul_add, hb0]
      omega
    rw [ha, hb]
    omega

/-- Odd-k constant rational inequality: 2*(5 r^2 + 4 r - 4) < 13*(r^2 + r) for all r >= 1. -/
theorem odd_k_constant_bound (r : Nat) (hr : 1 ≤ r) :
    2 * (5 * (r * r) + 4 * r - 4) < 13 * (r * r + r) := by
  have hrr : 1 ≤ r * r := Nat.mul_le_mul hr hr
  omega

/-- Scaled evaluation q^3 * (y^3 - 5y^2 + 6y - 1) for the P_6 squared-eigenvalue cubic. -/
def qP6Scaled (p q : Int) : Int :=
  p^3 - 5 * p^2 * q + 6 * p * q^2 - q^3

/-- Complete human-checkable rational brackets for P_6 roots, eliminating computer enumeration
    for k = 4 across ALL n >= 5:
    - q(19/100) < 0, q(1/5) > 0, q(39/25) < 0, q(13/4) > 0
    - sqrt(13/4) < 1803/1000, sqrt(39/25) < 5/4, 2*(1803/1000 + 5/4) < 123/20 < ||S(2;2,1)||_4
    - n = 7: 32 > (281/50)^2; n = 8: 44 > (331/50)^2. -/
theorem k4_computer_free_certificates :
    qP6Scaled 19 100 < 0 ∧
    0 < qP6Scaled 1 5 ∧
    qP6Scaled 39 25 < 0 ∧
    0 < qP6Scaled 13 4 ∧
    13 * 1000 * 1000 < 4 * 1803 * 1803 ∧
    39 * 16 < 25 * 25 ∧
    2 * (1803 * 4 + 5 * 1000) * 20 < 123 * 4000 ∧
    (123 * 123 - 20 * 400) * (123 * 123 - 20 * 400) < 320 * 400 * 400 ∧
    281 * 281 < 32 * 50 * 50 ∧
    331 * 331 < 44 * 50 * 50 := by
  decide

/-- Complete computer-free rational certificates for k = 3 rank-4 rigidity across ALL n >= 6:
    - Analytic n >= 12: 49/(9*11) < 4/5 and (4/sqrt(10) > 5/4, i.e., 256 > 250)
    - Explicit rational check 144 * p * (s^2 - 4p) > Q^2 for n = 7..11 (D(1,4), D(1,5), D(1,6), D(2,6), D(2,7))
    - Plus k = 3, n = 7 star counterexample (81/16)^2 > 24 and odd-k n^{-7/2} constant 77*48 < 3744. -/
def k3RatPass (s p : Int) : Bool :=
  -- Scaled by 100 to clear denominators: R10 = 25*s - 8, Q100 = R10^2 - 225*s^2 - 700*p
  let r10 := 25 * s - 8
  let q100 := r10 * r10 - 225 * s * s - 700 * p
  decide (q100 < 0) || decide (1440000 * p * (s * s - 4 * p) > q100 * q100)

theorem k3_computer_free_certificates :
    49 * 5 < 4 * 9 * 11 ∧
    25 * 10 < 16 * 16 ∧
    k3RatPass 6 4 = true ∧
    k3RatPass 7 5 = true ∧
    k3RatPass 8 6 = true ∧
    k3RatPass 9 12 = true ∧
    k3RatPass 10 14 = true ∧
    24 * 16 * 16 < 81 * 81 ∧
    77 * 48 < 3744 := by
  decide

end NikiforovKyFan
