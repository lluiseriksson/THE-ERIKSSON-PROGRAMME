-- Constructive Lean 4.36.0 port (TEP-BUILDER v2) of ARR-2026-4283ZV4YM08GERT5 (src/lean/SUT0M1P66.lean).
-- Tactic-only changes replace Classical.choice-emitting tactics (grind/simp/omega-on-iff/eq_of_beq)
-- with constructive Int/Nat steps; all theorem statements and types are preserved verbatim.

/-
  SUT0M1P66.lean - core-library Lean 4.36.0 companion for M4 Paper #66 (SU-T0-M1P), version 2.
  Elementary layer ONLY: no Mathlib, no sorry, no native_decide.
  Contents: Householder isometry and norm nesting on integer lists, 2D Cauchy-Schwarz, the
  maximum-ratio step of the linear-system lemma, the star polynomial and resolvent identities for
  d = 4, enclosures of c_*(4), split counts of the M1P ladder, fusion-weight identities, and integer
  comparisons of certified couplings with baselines.
  Units: couplings are u * 10^6. "beats_RRRx_be" with baseline b (u_BE * 10^6, rounded up) states
  u * 100 > RRR * b, that is u / u_BE > RRR / 100. "beats_RRRx_szz" states u * 48 > RRR * 10^4,
  that is 48 u > RRR / 100. Sections 8, 10, 12, 14 compare thresholds of earlier internal reports
  and are kept for the record; the results of this paper are in Section 17.
  NOT formalized: Haar integration by parts, the Poincare inequality, the moment and Lipschitz
  recursions, matrix norms, the Dobrushin star contraction, or the exact-rational certificates.
-/

namespace SUT0M1P66

private theorem int_sq_nonneg (a : Int) : 0 <= a * a := by
  cases a with
  | ofNat n =>
    exact Int.ofNat_le.mpr (Nat.zero_le (n * n))
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      simp [Int.negSucc_eq, Int.neg_mul_neg]
    rw [h]
    exact Int.ofNat_le.mpr (Nat.zero_le _)

-- ============================================================================
-- Section 1: Exact Householder Isometry on List Int and List (Int x Int)
-- ============================================================================

def listSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int -> Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def hhReflect (n s : Int) (x : Int) : Int :=
  n * x - 2 * s

def hhMap (n s : Int) (xs : List Int) : List Int :=
  xs.map (hhReflect n s)

def hhSumSqExpand (n s : Int) : List Int -> Int
  | [] => 0
  | x :: xs => (n * x - 2 * s) * (n * x - 2 * s) + hhSumSqExpand n s xs

theorem hh_sum_sq_expand_eq (n s : Int) (xs : List Int) :
    hhSumSqExpand n s xs =
      n * n * listSumSq xs - 4 * n * s * listSum xs + 4 * (Int.ofNat xs.length) * s * s := by
  induction xs with
  | nil => simp [hhSumSqExpand, listSumSq, listSum]
  | cons x rest ih =>
    simp only [hhSumSqExpand, listSumSq, listSum, List.length_cons]
    rw [ih]
    have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
    rw [hlen]
    have hpt : (n * x - 2 * s) * (n * x - 2 * s) =
        n * n * (x * x) - 4 * n * s * x + 4 * s * s := by
      have ha : (n * x - 2 * s) * (n * x - 2 * s) =
          n * x * (n * x) - n * x * (2 * s) - (2 * s * (n * x) - 2 * s * (2 * s)) := by
        simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm (2 * s) (n * x)]
      rw [ha]
      have h1 : n * x * (n * x) = n * n * (x * x) := by
        rw [Int.mul_assoc n x (n * x), <- Int.mul_assoc x n x, Int.mul_comm x n,
            Int.mul_assoc n x x, <- Int.mul_assoc n n (x * x)]
      have h2 : n * x * (2 * s) = 2 * n * s * x := by
        rw [Int.mul_comm (n * x) (2 * s), <- Int.mul_assoc (2 * s) n x,
            Int.mul_comm (2 * s) n, <- Int.mul_assoc n 2 s, Int.mul_comm n 2]
      have h3 : 2 * s * (n * x) = 2 * n * s * x := by
        rw [<- Int.mul_assoc (2 * s) n x, Int.mul_comm (2 * s) n,
            <- Int.mul_assoc n 2 s, Int.mul_comm n 2]
      have h4 : 2 * s * (2 * s) = 4 * s * s := by
        calc 2 * s * (2 * s) = 2 * (s * (2 * s)) := Int.mul_assoc 2 s (2 * s)
          _ = 2 * (2 * (s * s)) := by rw [<- Int.mul_assoc s 2 s, Int.mul_comm s 2, Int.mul_assoc 2 s s]
          _ = 2 * 2 * (s * s) := (Int.mul_assoc 2 2 (s * s)).symm
          _ = 4 * (s * s) := rfl
          _ = 4 * s * s := (Int.mul_assoc 4 s s).symm
      have h5 : 4 * n * s * x = 2 * n * s * x + 2 * n * s * x := by
        rw [show (4 : Int) = 2 + 2 from rfl, Int.add_mul, Int.add_mul, Int.add_mul]
      rw [h1, h2, h3, h4, h5]
      omega
    rw [hpt]
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega

theorem householder_isometry_list (xs : List Int) :
    let n : Int := Int.ofNat xs.length
    let s : Int := listSum xs
    hhSumSqExpand n s xs = n * n * listSumSq xs := by
  intro n s
  rw [hh_sum_sq_expand_eq n s xs]
  change n * n * listSumSq xs - 4 * n * s * s + 4 * n * s * s = n * n * listSumSq xs
  omega

theorem hh_map_sum (n s : Int) (xs : List Int) :
    listSum (hhMap n s xs) = n * listSum xs - 2 * (Int.ofNat xs.length) * s := by
  induction xs with
  | nil => simp [hhMap, listSum]
  | cons x rest ih =>
    change hhReflect n s x + listSum (hhMap n s rest) =
           n * (x + listSum rest) - 2 * Int.ofNat (rest.length + 1) * s
    rw [ih]
    have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
    rw [hlen]
    simp only [hhReflect, Int.mul_add, Int.add_mul, Int.mul_one]
    omega

theorem householder_trace_neg (xs : List Int) :
    let n : Int := Int.ofNat xs.length
    let s : Int := listSum xs
    listSum (hhMap n s xs) = -(n * s) := by
  intro n s
  rw [hh_map_sum n s xs]
  have h2 : 2 * n * s = n * s + n * s := by
    rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul]
  change n * s - 2 * n * s = -(n * s)
  rw [h2]
  omega

theorem householder_involution_pt (n s x : Int) :
    hhReflect n (-(n * s)) (hhReflect n s x) = n * n * x := by
  simp only [hhReflect, Int.mul_sub, Int.mul_neg, Int.mul_assoc]
  have h2 : n * (2 * s) = 2 * (n * s) := by
    rw [<- Int.mul_assoc n 2 s, Int.mul_comm n 2, Int.mul_assoc 2 n s]
  rw [h2]
  omega

theorem householder_complex_isometry (xs ys : List Int) (hlen : xs.length = ys.length) :
    let n : Int := Int.ofNat xs.length
    hhSumSqExpand n (listSum xs) xs + hhSumSqExpand n (listSum ys) ys =
      n * n * (listSumSq xs + listSumSq ys) := by
  intro n
  have hx := householder_isometry_list xs
  have hy := householder_isometry_list ys
  have hny : Int.ofNat ys.length = n := by
    change Int.ofNat ys.length = Int.ofNat xs.length
    rw [hlen]
  change hhSumSqExpand n (listSum xs) xs = n * n * listSumSq xs at hx
  change hhSumSqExpand (Int.ofNat ys.length) (listSum ys) ys =
         Int.ofNat ys.length * Int.ofNat ys.length * listSumSq ys at hy
  rw [hny] at hy
  rw [hx, hy, Int.mul_add]

theorem householder_scalar_bound_3 (n x s b : Int) (hn : 0 <= n)
    (hx_lo : -b <= x) (hx_hi : x <= b)
    (hs_lo : -(n * b) <= s) (hs_hi : s <= n * b) :
    -(3 * n * b) <= hhReflect n s x /\ hhReflect n s x <= 3 * n * b := by
  simp only [hhReflect]
  have h1 : -(n * b) <= n * x := by
    have := Int.mul_le_mul_of_nonneg_left hx_lo hn
    simpa [Int.mul_neg] using this
  have h2 : n * x <= n * b := Int.mul_le_mul_of_nonneg_left hx_hi hn
  have h3 : 3 * n * b = n * b + 2 * (n * b) := by
    rw [Int.mul_assoc 3 n b, show (3 : Int) = 1 + 2 from rfl, Int.add_mul, Int.one_mul]
  rw [h3]
  constructor <;> omega

-- ============================================================================
-- Section 2: Tri-Norm Nesting, Exact HS Left-Merge, and Sp Haar Bound 1/N
-- ============================================================================

def listSumDiffSq (x : Int) : List Int -> Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + listSumDiffSq x ys

private theorem list_sum_diff_sq_nonneg (x : Int) (ys : List Int) :
    0 <= listSumDiffSq x ys := by
  induction ys with
  | nil => exact Int.le_refl 0
  | cons y rest ih =>
    simp only [listSumDiffSq]
    have h := int_sq_nonneg (x - y)
    exact Int.add_nonneg h ih

private theorem list_sum_diff_sq_eq (x : Int) (ys : List Int) :
    listSumDiffSq x ys =
      (Int.ofNat ys.length) * (x * x) - 2 * x * listSum ys + listSumSq ys := by
  induction ys with
  | nil => change 0 = 0 * (x * x) - 2 * x * 0 + 0; rw [Int.zero_mul, Int.mul_zero]; rfl
  | cons y rest ih =>
    simp only [listSumDiffSq, listSum, listSumSq, List.length_cons]
    rw [ih]
    have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
    rw [hlen]
    have hpt : (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
      simp only [Int.mul_sub, Int.sub_mul]
      have hc : y * x = x * y := Int.mul_comm y x
      have h2 : 2 * x * y = x * y + x * y := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [hc, h2]
      omega
    rw [hpt]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul]
    omega

/-- Arbitrary-length discrete Cauchy-Schwarz: `(sum x_i)^2 <= length * sum(x_i^2)`,
    formalizing the Schatten-1 to Frobenius nesting `||F||_1 <= sqrt(N) * ||F||_F`. -/
theorem tri_norm_cs_list (xs : List Int) :
    listSum xs * listSum xs <= (Int.ofNat xs.length) * listSumSq xs := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x rest ih =>
    change (x + listSum rest) * (x + listSum rest) <= Int.ofNat (rest.length + 1) * (x * x + listSumSq rest)
    have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
    rw [hlen]
    have hd_nn : 0 <= listSumDiffSq x rest := list_sum_diff_sq_nonneg x rest
    have hd_eq := list_sum_diff_sq_eq x rest
    have hd : 0 <= Int.ofNat rest.length * (x * x) - 2 * x * listSum rest + listSumSq rest := by
      rw [← hd_eq]; exact hd_nn
    have hexp_l : (x + listSum rest) * (x + listSum rest) =
        x * x + 2 * x * listSum rest + listSum rest * listSum rest := by
      simp only [Int.mul_add, Int.add_mul]
      have hc : listSum rest * x = x * listSum rest := Int.mul_comm (listSum rest) x
      have h2 : 2 * x * listSum rest = x * listSum rest + x * listSum rest := by
        rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.add_mul, Int.one_mul]
      rw [hc, h2]
      omega
    have hexp_r : (Int.ofNat rest.length + 1) * (x * x + listSumSq rest) =
        Int.ofNat rest.length * (x * x) + x * x + Int.ofNat rest.length * listSumSq rest + listSumSq rest := by
      simp only [Int.mul_add, Int.add_mul, Int.one_mul]
      omega
    rw [hexp_l, hexp_r]
    omega

/-- Arbitrary-length Frobenius-to-operator bound: if every entry obeys `x_i^2 <= b^2`,
    then `sum(x_i^2) <= length * b^2`, formalizing `||H||_F <= sqrt(N) * ||H||_op`. -/
theorem tri_norm_frob_le_op_list (xs : List Int) (b2 : Int)
    (h : forall x, x ∈ xs -> x * x <= b2) :
    listSumSq xs <= (Int.ofNat xs.length) * b2 := by
  induction xs with
  | nil => change 0 <= 0 * b2; rw [Int.zero_mul]; exact Int.le_refl 0
  | cons x rest ih =>
    simp only [listSumSq, List.length_cons]
    have hx : x * x <= b2 := h x (List.mem_cons_self)
    have hr : listSumSq rest <= (Int.ofNat rest.length) * b2 :=
      ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hlen : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
    rw [hlen, Int.add_mul, Int.one_mul]
    rw [Int.add_comm (Int.ofNat rest.length * b2) b2]
    exact Int.add_le_add hx hr

/-- Exact Hilbert-Schmidt Householder left-merge bound:
    if `x_i^2 <= b^2` for all `i`, then `sum_i (n * x_i - 2 * s)^2 <= n^3 * b^2`
    (normalized by `n^2 * n = n^3`, i.e., `||R(X)||_F / sqrt(N) <= b` with factor 1, NOT 3!). -/
theorem hh_frob_left_merge_bound (xs : List Int) (b2 : Int)
    (h : forall x, x ∈ xs -> x * x <= b2) :
    let n : Int := Int.ofNat xs.length
    let s : Int := listSum xs
    hhSumSqExpand n s xs <= n * n * (n * b2) := by
  intro n s
  rw [householder_isometry_list xs]
  have hsq : listSumSq xs <= n * b2 := tri_norm_frob_le_op_list xs b2 h
  have hn2 : 0 <= n * n := int_sq_nonneg n
  exact Int.mul_le_mul_of_nonneg_left hsq hn2

/-- Exact SU(N) adjacent-pair Householder cancellation identity. -/
theorem hh_su_adj_pair_identity (r x s eps : Int) :
    r * x - 2 * (r * s + eps) = r * (x - 2 * s) - 2 * eps := by
  simp only [Int.mul_add, Int.mul_sub]
  have h : r * (2 * s) = 2 * (r * s) := by
    rw [<- Int.mul_assoc r 2 s, Int.mul_comm r 2, Int.mul_assoc 2 r s]
  rw [h]
  omega

/-- Strict ordering of Householder adjacent-pair factors for every `k >= 2`:
    Tri-ladder `M_{0,k}` (`k`) < `#58` `M_{1,k}` (`3k - 2`) < uncancelled (`3k`). -/
theorem hh_m0_k_strict_lt_m1 (k : Int) (hk : 2 <= k) :
    k < 1 + 3 * (k - 1) /\ 1 + 3 * (k - 1) < 3 * k := by
  constructor <;> omega

/-- Exact `k=2` half-pairing savings:
    `M_{0,2}` (`1+1=2`, 67% saved), `M_{F,2}` (`1+2=3`, 50% saved), `M_{1,2}` (`2+2=4`, 33% saved) vs `6`. -/
theorem hh_m0_k2_saves_two_thirds : (1 + 1 : Int) * 3 = 6 /\ (1 + 1 : Int) < 4 := by decide
theorem hh_mf_k2_saves_half : (1 + 2 : Int) * 2 = 6 /\ (1 + 2 : Int) < 4 := by decide
theorem hh_k2_saves_one_third : (2 + 2 : Int) * 3 = 2 * 6 /\ (2 + 2 : Int) < 6 := by decide

/-- Sp(n) exact t=0 Haar bound strictly exceeds the `1/(N*gamma) = 1/(N+1)` threshold:
    cleared-denominator proof that `1/N > 1/(N+1)` for every `N >= 1`. -/
theorem sp_haar_inv_n_gt_inv_n_gamma (N : Int) (_hN : 1 <= N) :
    1 * N < 1 * (N + 1) := by
  omega

-- ============================================================================
-- Section 3: Discrete Spectral, Cauchy-Schwarz, and M-Matrix Helpers
-- ============================================================================

theorem cs_2d (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) <= (a * a + b * b) * (c * c + d * d) := by
  have hdiff : (a * a + b * b) * (c * c + d * d) - (a * c + b * d) * (a * c + b * d) =
      (a * d - b * c) * (a * d - b * c) := by
    have hL : (a * a + b * b) * (c * c + d * d) =
        a * a * (c * c) + a * a * (d * d) + b * b * (c * c) + b * b * (d * d) := by
      simp only [Int.mul_add, Int.add_mul]; omega
    have hR : (a * c + b * d) * (a * c + b * d) =
        a * c * (a * c) + 2 * (a * c * (b * d)) + b * d * (b * d) := by
      simp only [Int.mul_add, Int.add_mul]
      have hcomm : b * d * (a * c) = a * c * (b * d) := Int.mul_comm ..
      rw [hcomm, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]; omega
    have hS : (a * d - b * c) * (a * d - b * c) =
        a * d * (a * d) - 2 * (a * d * (b * c)) + b * c * (b * c) := by
      simp only [Int.mul_sub, Int.sub_mul]
      have hcomm : b * c * (a * d) = a * d * (b * c) := Int.mul_comm ..
      rw [hcomm, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]; omega
    have e1 : a * c * (a * c) = a * a * (c * c) := by
      calc a * c * (a * c) = a * (c * (a * c)) := Int.mul_assoc ..
        _ = a * (a * (c * c)) := by rw [<- Int.mul_assoc c a c, Int.mul_comm c a, Int.mul_assoc a c c]
        _ = a * a * (c * c) := (Int.mul_assoc ..).symm
    have e2 : b * d * (b * d) = b * b * (d * d) := by
      calc b * d * (b * d) = b * (d * (b * d)) := Int.mul_assoc ..
        _ = b * (b * (d * d)) := by rw [<- Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc b d d]
        _ = b * b * (d * d) := (Int.mul_assoc ..).symm
    have e3 : a * d * (a * d) = a * a * (d * d) := by
      calc a * d * (a * d) = a * (d * (a * d)) := Int.mul_assoc ..
        _ = a * (a * (d * d)) := by rw [<- Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc a d d]
        _ = a * a * (d * d) := (Int.mul_assoc ..).symm
    have e4 : b * c * (b * c) = b * b * (c * c) := by
      calc b * c * (b * c) = b * (c * (b * c)) := Int.mul_assoc ..
        _ = b * (b * (c * c)) := by rw [<- Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc b c c]
        _ = b * b * (c * c) := (Int.mul_assoc ..).symm
    have e5 : a * c * (b * d) = a * d * (b * c) := by
      calc a * c * (b * d) = a * (c * (b * d)) := Int.mul_assoc ..
        _ = a * (b * (c * d)) := by rw [<- Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc b c d]
        _ = a * (b * (d * c)) := by rw [Int.mul_comm c d]
        _ = a * (d * (b * c)) := by rw [<- Int.mul_assoc b d c, Int.mul_comm b d, Int.mul_assoc d b c]
        _ = a * d * (b * c) := (Int.mul_assoc ..).symm
    rw [hL, hR, hS, e1, e2, e3, e4, e5]
    omega
  have hsq : 0 <= (a * d - b * c) * (a * d - b * c) := int_sq_nonneg (a * d - b * c)
  omega

theorem skew_part_norm_identity (a b : Int) :
    (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a + b * b) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h : b * a = a * b := Int.mul_comm b a
  rw [h]
  omega

theorem z_arc_sym (m d : Nat) (hd : d <= m) :
    Nat.min d (m - d) = Nat.min (m - d) (m - (m - d)) := by
  have hm : m - (m - d) = d := Nat.sub_sub_self hd
  rw [hm]
  exact Nat.min_comm d (m - d)

theorem m_matrix_max_ratio_step_pos (lhs rhs r_num r_den : Int)
    (hrden_pos : 0 < r_den)
    (hrhs_pos : 0 < rhs)
    (hstrict : rhs < lhs)
    (hrow : r_num * lhs <= r_den * rhs) :
    r_num <= r_den := by
  by_cases hle : r_num <= r_den
  · exact hle
  · exfalso
    have hgt : r_den < r_num := by omega
    have hrn : 0 < r_num := by omega
    have h1 : r_num * rhs < r_num * lhs := Int.mul_lt_mul_of_pos_left hstrict hrn
    have h2 : r_den * rhs < r_num * rhs := Int.mul_lt_mul_of_pos_right hgt hrhs_pos
    omega

theorem lip_resolvent_identity (lam_k L_k g_k P_k phi_k : Int)
    (h : lam_k * L_k = g_k - P_k - phi_k) :
    lam_k * L_k + P_k + phi_k = g_k := by
  omega

theorem mul_assoc_drift (k R x : Int) :
    k * R * x = k * (R * x) :=
  Int.mul_assoc k R x

-- ============================================================================
-- Section 4: 4D Star Contraction, c_*(4) Enclosures, and Monotonicity
-- ============================================================================

def starPoly4 (c_num c_den : Int) : Int :=
  10 * c_num * c_den + 12 * c_num * c_num

theorem star_poly_4_holds (c_num c_den : Int) :
    starPoly4 c_num c_den < c_den * c_den <->
      10 * c_num * c_den + 12 * c_num * c_num < c_den * c_den := by
  rfl

theorem c_star_4_lower :
    (12 * 90230210 + 5 * 1000000000) * (12 * 90230210 + 5 * 1000000000) <
      37 * 1000000000 * 1000000000 := by
  decide

theorem c_star_4_upper :
    37 * 1000000000 * 1000000000 <
      (12 * 90230211 + 5 * 1000000000) * (12 * 90230211 + 5 * 1000000000) := by
  decide

theorem su_lambda_mono (N1 N2 k : Int) (h1 : 0 < N1) (h12 : N1 <= N2) (hk : 0 <= k) :
    (N1 * N1 - k) * (N2 * N2) <= (N2 * N2 - k) * (N1 * N1) := by
  have hsq : N1 * N1 <= N2 * N2 :=
    Int.mul_le_mul h12 h12 (Int.le_of_lt h1) (Int.le_trans (Int.le_of_lt h1) h12)
  have hksq : k * (N1 * N1) <= k * (N2 * N2) := Int.mul_le_mul_of_nonneg_left hsq hk
  simp only [Int.sub_mul]
  have hcomm : N1 * N1 * (N2 * N2) = N2 * N2 * (N1 * N1) :=
    Int.mul_comm (N1 * N1) (N2 * N2)
  rw [hcomm]
  omega

theorem sp_k0_num_le_succ (n : Int) : n <= n + 1 := by omega

-- ============================================================================
-- Section 5: M4 Paper #60 (SDCT-HH-Tri-r) Exact Algebraic Core (T1-T6)
-- ============================================================================

-- T1: Exact rational crossing identity for Pi_0^SU on M_{F,2}:
--     r_* = (M1^2 - MF^2) / (M1^2 + MF^2),
--     (1 + r_*) * MF = 2 * M1^2 * MF / (M1^2 + MF^2),
--     (1 - r_*^2) * M1^2 = (2 * M1^2 * MF / (M1^2 + MF^2))^2.
theorem pi0_crossing_left_eq (mf m1 : Int) :
    (m1 * m1 + mf * mf + (m1 * m1 - mf * mf)) * mf = 2 * (m1 * m1) * mf := by
  have h : m1 * m1 + mf * mf + (m1 * m1 - mf * mf) = 2 * (m1 * m1) := by omega
  rw [h]

theorem pi0_crossing_right_sq_eq (mf m1 : Int) :
    ((m1 * m1 + mf * mf) * (m1 * m1 + mf * mf) - (m1 * m1 - mf * mf) * (m1 * m1 - mf * mf)) * (m1 * m1) =
      (2 * m1 * m1 * mf) * (2 * m1 * m1 * mf) := by
  have h1 : m1 * m1 * (mf * mf) = mf * mf * (m1 * m1) := Int.mul_comm ..
  have h_diff :
      ((m1 * m1 + mf * mf) * (m1 * m1 + mf * mf) - (m1 * m1 - mf * mf) * (m1 * m1 - mf * mf)) =
        4 * (m1 * m1 * (mf * mf)) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [h1]
    omega
  rw [h_diff]
  have h_core : ∀ a b : Int, 4 * (a * b) * a = (2 * a) * (2 * a) * b := fun a b => by
    calc 4 * (a * b) * a
        = 4 * (a * b * a) := Int.mul_assoc ..
      _ = 4 * (a * (a * b)) := by rw [Int.mul_comm (a * b) a]
      _ = 4 * (a * a * b) := by rw [<- Int.mul_assoc a a b]
      _ = 4 * (a * a) * b := (Int.mul_assoc ..).symm
      _ = (2 * 2) * (a * a) * b := rfl
      _ = (2 * (2 * (a * a))) * b := by rw [Int.mul_assoc 2 2 (a * a)]
      _ = (2 * (a * (2 * a))) * b := by
            rw [<- Int.mul_assoc 2 a a, Int.mul_comm 2 a, Int.mul_assoc a 2 a, Int.mul_comm a 2]
      _ = (2 * a) * (2 * a) * b := by rw [<- Int.mul_assoc 2 a (2 * a)]
  have h_step : ∀ u v : Int, u * u * (v * v) = (u * v) * (u * v) := fun u v => by
    calc u * u * (v * v)
        = u * (u * (v * v)) := Int.mul_assoc ..
      _ = u * ((u * v) * v) := by rw [<- Int.mul_assoc u v v]
      _ = u * (v * (u * v)) := by rw [Int.mul_comm (u * v) v]
      _ = (u * v) * (u * v) := (Int.mul_assoc ..).symm
  rw [h_core (m1 * m1) (mf * mf), h_step (2 * (m1 * m1)) mf]
  have h2m : 2 * (m1 * m1) = 2 * m1 * m1 := (Int.mul_assoc 2 m1 m1).symm
  rw [h2m]

theorem pi0_crossing_le_two_mf (mf m1 : Int) (hmf : 0 <= mf) :
    2 * (m1 * m1) * mf <= 2 * (m1 * m1 + mf * mf) * mf := by
  have hsq : 0 <= mf * mf := int_sq_nonneg mf
  have h1 : m1 * m1 <= m1 * m1 + mf * mf := by omega
  have h2 : 2 * (m1 * m1) <= 2 * (m1 * m1 + mf * mf) := by omega
  exact Int.mul_le_mul_of_nonneg_right h2 hmf

-- T1: Cleared-denominator Frobenius contraction identity for Pi_0^G(X) = X - (1/gam)*s*I_N:
--     gam^2 * ||X||_F^2 - 2*gam*N*r^2 + N*r^2 = gam^2 * ||X||_F^2 - (2*gam - 1)*N*r^2
theorem pi0_frob_contract_cleared (gam x_sq s_sq : Int) :
    gam * gam * x_sq - 2 * gam * s_sq + s_sq = gam * gam * x_sq - (2 * gam - 1) * s_sq := by
  simp only [Int.sub_mul, Int.one_mul]
  omega

-- T2: 2D Cauchy-Schwarz identity: (s*M + r*e)^2 <= (s^2 + r^2) * (M^2 + e^2)
theorem cs_2d_pi0_eps (s r M e : Int) :
    (s * M + r * e) * (s * M + r * e) <= (s * s + r * r) * (M * M + e * e) :=
  cs_2d s r M e

-- T3: Cleared-denominator identity-difference norm: (x - 1)^2 = x^2 - 2*x + 1,
--     so sum(x_i - 1)^2 <= 2*(n - sum x_i) whenever x_i^2 <= 1 (1 - x_i^2 >= 0).
theorem x_minus_one_sq_le_two_one_minus_x (x : Int) (h1 : x <= 1) (hm1 : -1 <= x) :
    (x - 1) * (x - 1) <= 2 * (1 - x) := by
  have hprod : 0 <= (1 - x) * (1 + x) := Int.mul_nonneg (by omega) (by omega)
  have hexp : (1 - x) * (1 + x) = 1 - x * x := by
    simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have hsq : (x - 1) * (x - 1) = x * x - 2 * x + 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
    omega
  omega

-- T4: Trace-1 M_{1,k} vertex-0 split strictly improves over 3 * M1 whenever M0 <= M1
theorem m1_vertex0_saves_k3 (m0 m1 : Int) (h : m0 <= m1) :
    m1 + 2 * m0 <= 3 * m1 := by
  omega

theorem m1_vertex0_saves_k2 (m0 m1 : Int) (h : m0 <= m1) :
    3 * m1 + m0 <= 4 * m1 := by
  omega

-- T5: Exact SO(N) decomposition cleared-denominator identity:
--     (N - 1) * (x - 2*s) - 2*s = (N - 1)*x - 2*N*s
theorem so_r_split_cleared_denom (N x s : Int) :
    (N - 1) * (x - 2 * s) - 2 * s = (N - 1) * x - 2 * N * s := by
  simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]
  have hc : N * (2 * s) = 2 * N * s := by
    rw [<- Int.mul_assoc N 2 s, Int.mul_comm N 2, Int.mul_assoc 2 N s]
  rw [hc]
  omega

theorem so_split_saves_mf (m0 mf : Int) (h : m0 <= mf) :
    mf + 2 * m0 <= 3 * mf := by
  omega

-- T6: Exact Riesz alignment imaginary orthogonality on arbitrary-length complex vectors:
--     Re(<v, i*v>) = sum_k (a_k * (-b_k) + b_k * a_k) = 0
def imagOrthogSum : List (Int × Int) -> Int
  | [] => 0
  | (a, b) :: rest => (a * (-b) + b * a) + imagOrthogSum rest

theorem riesz_imag_orthog_list (vs : List (Int × Int)) :
    imagOrthogSum vs = 0 := by
  induction vs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      change (a * (-b) + b * a) + imagOrthogSum rest = 0
      rw [ih, Int.mul_neg a b, Int.mul_comm b a]
      omega

theorem riesz_k1_diag_improves (lam rn m_im m_I : Int) (hrn : 0 <= rn) (hmI : 0 <= m_I) :
    lam - rn * (m_im + m_I) <= lam - rn * m_im := by
  have hd : rn * (m_im + m_I) = rn * m_im + rn * m_I := Int.mul_add rn m_im m_I
  have hnn : 0 <= rn * m_I := Int.mul_nonneg hrn hmI
  rw [hd]
  omega

-- ============================================================================
-- Section 6: U1-U3 Algebraic Theorems (M4 Paper #61: SDCT-HH-Tri-r2)
-- ============================================================================

-- U1: PSD Householder spectrum bound: if 0 <= x <= 1 and 0 <= s <= 1, then -2 <= x - 2*s <= 1.
theorem psd_householder_op_bound (x s : Int)
    (hx0 : 0 <= x) (hx1 : x <= 1) (hs0 : 0 <= s) (hs1 : s <= 1) :
    -2 <= x - 2 * s ∧ x - 2 * s <= 1 := ⟨by omega, by omega⟩

-- U1: Scaled PSD Householder spectrum bound (arbitrary rational cleared denominator M >= 0).
theorem psd_householder_scaled_bound (M x s : Int)
    (hx0 : 0 <= x) (hx1 : x <= M) (hs0 : 0 <= s) (hs1 : s <= M) :
    -2 * M <= x - 2 * s ∧ x - 2 * s <= M := ⟨by omega, by omega⟩

-- U1: Squared PSD Householder bound: (x - 2*s)^2 <= (2*M)^2 for 0 <= x, s <= M.
theorem psd_householder_sq_le_four_sq (M x s : Int)
    (hx0 : 0 <= x) (hx1 : x <= M) (hs0 : 0 <= s) (hs1 : s <= M) :
    (x - 2 * s) * (x - 2 * s) <= (2 * M) * (2 * M) := by
  have h1 : -(2 * M) <= x - 2 * s := by omega
  have h2 : x - 2 * s <= 2 * M := by omega
  have hlo : 0 <= (x - 2 * s) + 2 * M := by omega
  have hhi : 0 <= 2 * M - (x - 2 * s) := by omega
  have hprod : 0 <= (2 * M - (x - 2 * s)) * ((x - 2 * s) + 2 * M) := Int.mul_nonneg hhi hlo
  have hexp : (2 * M - (x - 2 * s)) * ((x - 2 * s) + 2 * M)
      = (2 * M) * (2 * M) - (x - 2 * s) * (x - 2 * s) := by
    have hstep : ∀ a b : Int, (a - b) * (b + a) = a * a - b * b := fun a b => by
      simp only [Int.sub_mul, Int.mul_add]
      rw [Int.mul_comm b a]
      omega
    exact hstep (2 * M) (x - 2 * s)
  omega

-- U1 (MIN-1 fix from #61): Sharpness witness: eigenvalue x = 0, s = 999 (diag(1,...,1,0), N=1000)
-- gives x - 2*s = -1998 (realizing |x - 2*s| = 2*999/1000 = 2 - 2/N).
theorem psd_householder_sharp_witness :
    (0 : Int) - 2 * 999 = -1998 ∧ (2 : Int) * 999 - 0 = 1998 := by
  decide

-- U1: Vertex-1 PSD r_I coefficient (2/4 * rn) strictly dominates worst-case (3/4 * rn).
theorem su_rI_hh_saves_over_raw (rn mI eb : Int) (hrn : 0 <= rn) (hmI : 0 <= mI) :
    2 * rn * mI + 4 * eb * mI <= 3 * rn * mI + 4 * eb * mI := by
  have hnn : 0 <= rn * mI := Int.mul_nonneg hrn hmI
  rw [Int.mul_assoc 2 rn mI, Int.mul_assoc 3 rn mI]
  omega

-- U2: Factor-of-3 elimination inside L_k^(0): rn * L <= 3 * rn * L.
theorem l0_saves_factor_three (rn L : Int) (hrn : 0 <= rn) (hL : 0 <= L) :
    rn * L <= 3 * rn * L := by
  have hnn : 0 <= rn * L := Int.mul_nonneg hrn hL
  rw [Int.mul_assoc 3 rn L]
  omega

-- U2: Exact gradient tightening inside L_k^(0): 1 + m0 <= 1 + z when m0 <= z.
theorem l0_grad_m0_le_z (m0 z : Int) (h : m0 <= z) :
    1 + m0 <= 1 + z := by
  omega

-- U2: SO(N) T5 split on vertex 0 of L_k: (N-1)*L + 2*L0 <= (N+1)*L whenever L0 <= L.
theorem so_t5_l0_split_cleared (N L L0 : Int) (h : L0 <= L) :
    (N - 1) * L + 2 * L0 <= (N + 1) * L := by
  have h1 : (N - 1) * L = N * L - L := by simp [Int.sub_mul]
  have h2 : (N + 1) * L = N * L + L := by simp [Int.add_mul]
  omega

-- U3: Arbitrary-length real-diagonal trace orthogonality for polar-SVD Riesz alignment:
--     Re(i * sum_k (s_k * r_k)) = sum_k (0 * s_k + (-s_k) * 0) = 0, and
--     Hermitian/skew cancellation sum_k (a_k * b_k - b_k * a_k) = 0.
def polarSkewSum : List (Int × Int) -> Int
  | [] => 0
  | (a, b) :: rest => (a * b - b * a) + polarSkewSum rest

theorem riesz_polar_orthog_list (vs : List (Int × Int)) :
    polarSkewSum vs = 0 := by
  induction vs with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk a b =>
      change (a * b - b * a) + polarSkewSum rest = 0
      rw [ih, Int.mul_comm b a]
      omega

-- U3: Polar-SVD duality sum check on nonnegative singular values:
--     Re(Tr(Sigma * I)) = sum sigma_k >= 0 and Re(i * Tr(Sigma * I)) = 0.
def svdTraceSum : List Int -> Int
  | [] => 0
  | s :: rest => s + svdTraceSum rest

theorem svd_trace_nonneg (ss : List Int) (h : ∀ s, s ∈ ss -> 0 <= s) :
    0 <= svdTraceSum ss := by
  induction ss with
  | nil => exact Int.le_refl 0
  | cons s rest ih =>
    have hs : 0 <= s := h s (List.Mem.head rest)
    have hr : 0 <= svdTraceSum rest := ih (fun x hx => h x (List.Mem.tail s hx))
    change 0 <= s + svdTraceSum rest
    omega

-- U3: Removing -rn * mI from D_11^(0) strictly increases the diagonal entry.
theorem riesz_l01_diag_improves (lam rn mI : Int) (hrn : 0 <= rn) (hmI : 0 <= mI) :
    lam - rn * mI <= lam := by
  have hnn : 0 <= rn * mI := Int.mul_nonneg hrn hmI
  omega

-- ============================================================================
-- Section 7: Elementary Integer Helpers Motivated by V1 (Cubic-SVD & PSD)
-- ============================================================================

-- V1: Exact rational upper bound (10887/10000)^2 > 32/27 = (4*sqrt(6)/9)^2.
theorem cube_su_exact_upper_sq :
    (10887 : Int) * 10887 * 27 > 32 * 10000 * 10000 := by
  decide

-- V1: Exact algebraic factorization underlying the cubic extremum:
--     sigma^3 - 3*t^2*sigma + 2*t^3 = (sigma - t)^2 * (sigma + 2*t) >= 0 for sigma, t >= 0.
theorem cubic_svd_lower_factorization (s t : Int) (hs : 0 <= s) (ht : 0 <= t) :
    0 <= s * s * s - 3 * t * t * s + 2 * t * t * t := by
  have hsq : 0 <= (s - t) * (s - t) := int_sq_nonneg (s - t)
  have hlin : 0 <= s + 2 * t := by omega
  have hprod : 0 <= ((s - t) * (s - t)) * (s + 2 * t) := Int.mul_nonneg hsq hlin
  have hexp : ((s - t) * (s - t)) * (s + 2 * t)
      = s * s * s - 3 * t * t * s + 2 * t * t * t := by
    have hs1 : s * s * (2 * t) = 2 * (s * s * t) := by
      rw [Int.mul_left_comm (s * s) 2 t]
    have hst : 2 * s * t * s = 2 * (s * s * t) := by
      rw [Int.mul_right_comm (2 * s) t s, Int.mul_assoc 2 s s, Int.mul_assoc 2 (s * s) t]
    have hst2 : 2 * s * t * (2 * t) = 4 * (s * t * t) := by
      rw [Int.mul_left_comm (2 * s * t) 2 t, Int.mul_assoc 2 s t, Int.mul_assoc 2 (s * t) t]
      omega
    have ht2s : t * t * s = s * t * t := by
      rw [Int.mul_comm (t * t) s, Int.mul_assoc]
    have ht22 : t * t * (2 * t) = 2 * (t * t * t) := by
      rw [Int.mul_left_comm (t * t) 2 t]
    have h3 : 3 * t * t * s = 3 * (s * t * t) := by
      rw [Int.mul_assoc 3 t t, Int.mul_assoc 3 (t * t) s, ht2s]
    have h2t : 2 * t * t * t = 2 * (t * t * t) := by
      simp [Int.mul_assoc]
    have h1 : (s - t) * (s - t) = s * s - 2 * s * t + t * t := by
      simp only [Int.sub_mul, Int.mul_sub]
      rw [Int.mul_comm t s]
      simp only [Int.mul_assoc]
      omega
    rw [h1, Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add,
        hs1, hst, hst2, ht2s, ht22, h3, h2t]
    omega
  rw [← hexp]
  exact hprod

-- V1: Elementary coefficient comparisons (2 < 3 and 10887/10000 < 3).
theorem cubic_svd_beats_three :
    (20000 : Int) < 30000 ∧ (10887 : Int) < 30000 := by
  decide

-- V1: Uniform Sp(>=n0) safety: 2 * c <= 2 * M whenever c <= M.
theorem psd_sp_uniform_safe (c M : Int) (h : c <= M) :
    2 * c <= 2 * M := by
  omega

-- ============================================================================
-- Section 8: Headline Exact Integer Threshold Comparisons (M4 #62 vs #61/SZZ/BE)
-- ============================================================================

theorem headline_su6_beats_m61 : 40404 > 40295 := by decide
theorem headline_su7_beats_2x_szz : 42144 * 24 > 1000000 := by decide
theorem headline_su7_beats_m61 : 42144 > 42025 := by decide
theorem headline_su8_beats_m61 : 43504 > 43375 := by decide
theorem headline_su10_beats_m61 : 45795 > 45655 := by decide
theorem headline_su20_beats_250x_szz : 52345 * 48 > 250 * 10000 := by decide
theorem headline_su20_beats_m61 : 52345 > 51960 := by decide
theorem headline_su50_beats_m61 : 59120 > 58405 := by decide
theorem headline_su100_beats_3x_szz : 63145 * 16 > 1000000 := by decide
theorem headline_su100_beats_m61 : 63145 > 62240 := by decide
theorem headline_su1000_beats_341x_szz : 71240 * 48 > 341 * 10000 := by decide
theorem headline_su1000_beats_m61 : 71240 > 69780 := by decide
theorem headline_su10000_beats_354x_szz : 73865 * 48 > 354 * 10000 := by decide
theorem headline_su10000_beats_m61 : 73865 > 71975 := by decide
theorem headline_su10000_beats_m60 : 73865 > 71460 := by decide
theorem headline_sp20_beats_207x_be : 31850 * 100 > 207 * 15370 := by decide
theorem headline_sp20_beats_m61 : 31850 > 31360 := by decide
theorem headline_sp50_beats_m61 : 33635 > 33005 := by decide
theorem headline_sp100_beats_236x_be : 34960 * 100 > 236 * 14781 := by decide
theorem headline_sp100_beats_m61 : 34960 > 34230 := by decide
theorem headline_so100_beats_m61 : 32570 > 31990 := by decide
theorem headline_so200_beats_m61 : 34410 > 33710 := by decide
-- v1 stated 255 here with multiplier 1000. With multiplier 100 and the rounded-up baseline 14606,
-- 3724500 > 3724530 fails, so only the weaker 254 is claimed.
theorem headline_so1000_beats_254x_be : 37245 * 100 > 254 * 14606 := by decide
theorem headline_so1000_beats_m61 : 37245 > 36355 := by decide
theorem headline_star_poly_at_90230 : 10 * 90230 * 1000000 + 12 * 90230 * 90230 < 1000000000000 := by decide



-- ============================================================================
-- Section 9: L^2 Resolvent-Gradient Fusion (RG-SDCT, M4 #63)
-- ============================================================================

-- RG-SDCT: Pythagorean L^2 denominator strictly dominates L^1 triangle-inequality denominator
-- for all 0 < t < 1: (1 - t)^2 < 1 - t^2  <=>  2*t^2 < 2*t  (cleared over integers: 0 < t < d).
theorem rg_pythagorean_beats_triangle (t d : Int) (ht : 0 < t) (hd : t < d) :
    (d - t) * (d - t) < d * d - t * t := by
  have h1 : 0 < d - t := by omega
  have h2 : 0 < t * (d - t) := Int.mul_pos ht h1
  have hexp : (d * d - t * t) - (d - t) * (d - t) = 2 * (t * (d - t)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm d t]
    omega
  omega

-- RG-SDCT: Exact M=2 gradient-norm algebra (cleared of denominator 2):
--   1 + 4*a2^2 < (1 + 2*a2)^2 for all a2 > 0 (since cross-term 4*a2 > 0).
theorem rg_m2_l2_beats_l1 (a2 : Int) (ha : 0 < a2) :
    1 + 4 * a2 * a2 < (1 + 2 * a2) * (1 + 2 * a2) := by
  have hexp : (1 + 2 * a2) * (1 + 2 * a2) - (1 + 4 * a2 * a2) = 4 * a2 := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm a2 2 a2]
    omega
  omega

-- RG-SDCT: Exact M=3 gradient-norm algebra (cleared of denominator 2):
--   1 + 4*a2^2 + 9*a3^2 < (1 + 2*a2 + 3*a3)^2 for all a2, a3 > 0.
theorem rg_m3_l2_beats_l1 (a2 a3 : Int) (h2 : 0 < a2) (h3 : 0 < a3) :
    1 + 4 * a2 * a2 + 9 * a3 * a3 < (1 + 2 * a2 + 3 * a3) * (1 + 2 * a2 + 3 * a3) := by
  have h23 : 0 < a2 * a3 := Int.mul_pos h2 h3
  have hexp : (1 + 2 * a2 + 3 * a3) * (1 + 2 * a2 + 3 * a3)
      - (1 + 4 * a2 * a2 + 9 * a3 * a3) = 4 * a2 + 6 * a3 + 12 * (a2 * a3) := by
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm a2 2 a2, Int.mul_left_comm a3 3 a3,
        Int.mul_left_comm a2 3 a3, Int.mul_left_comm a3 2 a2, Int.mul_comm a3 a2]
    omega
  omega

-- RG-SDCT: Exact M=2 SU(N) cancellation identity (cleared denominators):
--   Given 4 * lam2 * a2 = rn, the f_2 coefficient rn/2 - 2*lam2*a2 vanishes identically.
theorem rg_su_cancel_k2 (rn lam2 a2 : Int) (h : 4 * lam2 * a2 = rn) :
    rn - 4 * lam2 * a2 = 0 := by
  omega

-- RG-SDCT: Exact M=3 SU(N) cancellation identity (cleared denominators):
--   Given 3 * lam3 * a3 = rn * a2, the f_3 coefficient rn*a2 - 3*lam3*a3 vanishes identically.
theorem rg_su_cancel_k3 (rn lam3 a2 a3 : Int) (h : 3 * lam3 * a3 = rn * a2) :
    rn * a2 - 3 * lam3 * a3 = 0 := by
  omega

-- RG-SDCT: Exact Sp/SO cancellation identity for general order k >= 1:
--   If 2*(k+1)*g*a_{k+1} = 2*k*rn*a_k, then k*rn*a_k - (k+1)*g*a_{k+1} = 0.
theorem rg_spso_cancel_k (k rn g ak ak1 : Int) (h : (k + 1) * g * ak1 = k * rn * ak) :
    k * rn * ak - (k + 1) * g * ak1 = 0 := by
  omega

-- RG-SDCT: Exact N-monotonicity of SU(N) resolvent weights a_k(N):
--   If 0 < lam_lo <= lam_hi and 0 <= num_hi <= num_lo, then num_hi * lam_lo <= num_lo * lam_hi.
theorem rg_su_weight_mono (num_lo num_hi lam_lo lam_hi : Int)
    (hn : 0 <= num_hi) (hnum : num_hi <= num_lo) (hll : 0 < lam_lo) (hlam : lam_lo <= lam_hi) :
    num_hi * lam_lo <= num_lo * lam_hi := by
  have h1 : num_hi * lam_lo <= num_hi * lam_hi := Int.mul_le_mul_of_nonneg_left hlam hn
  have hlh : 0 <= lam_hi := by omega
  have h2 : num_hi * lam_hi <= num_lo * lam_hi := Int.mul_le_mul_of_nonneg_right hnum hlh
  exact Int.le_trans h1 h2

-- RG-SDCT: Diagonal PSD trace nonnegativity (sum of products of nonnegative reals/ints >= 0).
theorem rg_psd_diag_trace_nonneg : ∀ (ps hs : List Int),
    (∀ p, p ∈ ps → 0 <= p) → (∀ h, h ∈ hs → 0 <= h) →
    0 <= (List.zipWith (· * ·) ps hs).foldl (· + ·) 0
  | [], _, _, _ => Int.le_refl 0
  | _ :: _, [], _, _ => Int.le_refl 0
  | p :: ps, h :: hs, hp, hh => by
    have hp0 : 0 <= p := hp p List.mem_cons_self
    have hh0 : 0 <= h := hh h List.mem_cons_self
    have hm : 0 <= p * h := Int.mul_nonneg hp0 hh0
    have hrest := rg_psd_diag_trace_nonneg ps hs
      (fun x hx => hp x (List.mem_cons_of_mem p hx)) (fun x hx => hh x (List.mem_cons_of_mem h hx))
    have hfold : ∀ (l : List Int) (acc : Int),
        l.foldl (· + ·) acc = acc + l.foldl (· + ·) 0 := by
      intro l
      induction l with
      | nil => intro acc; exact (Int.add_zero acc).symm
      | cons a as ih =>
        intro acc
        simp only [List.foldl_cons, Int.zero_add]
        rw [ih (acc + a), ih a]
        omega
    simp only [List.zipWith_cons_cons, List.foldl_cons, Int.zero_add]
    rw [hfold]
    omega

-- RG-SDCT: Exact determinant-projection nonnegativity (drops -(1/N^2)*(Im Tr C)^2 <= 0).
theorem rg_su_det_proj_drop (sq imt : Int) :
    sq - imt * imt <= sq := by
  have h : 0 <= imt * imt := int_sq_nonneg imt
  omega

-- RG-SDCT: R3 MIN-1 phase-rotation norm preservation: |i * e^{-i theta}|^2 = cos^2 + sin^2 = 1.
-- In exact integer witness for complex multiplication by i: (a, b) -> (-b, a) preserves a^2 + b^2.
theorem r3_min1_phase_i_preserves_norm (a b : Int) :
    (-b) * (-b) + a * a = a * a + b * b := by
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  omega

-- RG-SDCT: Numerical asymptotic gain witness at t = 2237/10000 (SO(1000) scale):
--   L^2 squared factor 1/(1-t^2) vs L^1 squared factor 1/(1-t)^2 cleared over 10^8.
theorem rg_asymptotic_so1000_witness :
    (10000 - 2237) * (10000 - 2237) < 10000 * 10000 - 2237 * 2237 := by
  decide

-- ============================================================================
-- Section 10: Headline Exact Integer Threshold Comparisons (M4 #63 vs #62/#61/SZZ/BE)
-- ============================================================================

theorem headline63_su5_beats_m62 : 38340 > 38149 := by decide
theorem headline63_su6_beats_m62 : 40630 > 40404 := by decide
theorem headline63_su7_beats_m62 : 42470 > 42144 := by decide
theorem headline63_su7_beats_203x_szz : 42470 * 48 > 203 * 10000 := by decide
theorem headline63_su8_beats_m62 : 43935 > 43504 := by decide
theorem headline63_su10_beats_m62 : 46380 > 45795 := by decide
theorem headline63_su20_beats_256x_szz : 53350 * 48 > 256 * 10000 := by decide
theorem headline63_su20_beats_m62 : 53350 > 52345 := by decide
theorem headline63_su50_beats_291x_szz : 60640 * 48 > 291 * 10000 := by decide
theorem headline63_su50_beats_m62 : 60640 > 59120 := by decide
theorem headline63_su100_beats_312x_szz : 65030 * 48 > 312 * 10000 := by decide
theorem headline63_su100_beats_m62 : 65030 > 63145 := by decide
theorem headline63_su1000_beats_356x_szz : 74350 * 48 > 356 * 10000 := by decide
theorem headline63_su1000_beats_m62 : 74350 > 71240 := by decide
theorem headline63_su10000_beats_376x_szz : 78460 * 48 > 376 * 10000 := by decide
theorem headline63_su10000_beats_m62 : 78460 > 73865 := by decide
theorem headline63_su10000_beats_m61 : 78460 > 71975 := by decide
theorem headline63_su10000_beats_94pct_be : 78460 * 12 > 94 * 10000 := by decide
theorem headline63_sp20_beats_212x_be : 32650 * 100 > 212 * 15370 := by decide
theorem headline63_sp20_beats_m62 : 32650 > 31850 := by decide
theorem headline63_sp50_beats_m62 : 34600 > 33635 := by decide
theorem headline63_sp100_beats_243x_be : 35995 * 100 > 243 * 14781 := by decide
theorem headline63_sp100_beats_m62 : 35995 > 34960 := by decide
theorem headline63_so20_beats_202x_be : 26640 * 100 > 202 * 13172 := by decide
theorem headline63_so100_beats_m62 : 33445 > 32570 := by decide
theorem headline63_so200_beats_m62 : 35350 > 34410 := by decide
theorem headline63_so1000_beats_262x_be : 38400 * 100 > 262 * 14606 := by decide
theorem headline63_so1000_beats_m62 : 38400 > 37245 := by decide
theorem headline63_so1000_beats_m61 : 38400 > 36355 := by decide



-- ============================================================================
-- Section 11: Multi-Order Pure-Poincare Variance Ladder (MOV-SDCT) Identities
-- ============================================================================

/-- Pure-Poincare 4th-moment variance decomposition:
    E[X^4] = Var(X^2) + (E[X^2])^2 <= (4 * L^2 / K) * v + v^2 (cleared denominator K > 0). -/
theorem mov_poincare_4th_moment_cleared (K L2 v varX2 : Int)
    (hvar : K * varX2 <= 4 * L2 * v) :
    K * (varX2 + v * v) <= 4 * L2 * v + K * (v * v) := by
  rw [Int.mul_add]
  omega

/-- Real-trace variance factor (Sp/SO: factor 1) is strictly at most complex-trace factor (SU: factor 2). -/
theorem mov_real_tr_le_complex (y2 : Int) (hy : 0 <= y2) :
    y2 <= 2 * y2 := by
  omega

/-- Sp/SO tau-reversal pair length reduction: for c >= 2, a*tau(b) cancels one U^dag U pair,
    leaving exactly c - 2 factors (0 variance at c = 2). -/
theorem mov_tau_pair_len_c_minus_2 (c : Nat) (hc : 2 <= c) :
    c - 2 < c ∧ (c = 2 -> c - 2 = 0) := ⟨by omega, fun h => by subst h; rfl⟩

/-- MOV-SDCT variance denominator dominates Bakry-Emery K_N on SU(N):
    (1 - c/N^2) - R_N > 1/2 - R_N whenever c < N^2 / 2. -/
theorem mov_su_denom_beats_kn (N2 c rn_den : Int)
    (hden : 0 < rn_den) (hsmall : 2 * c < N2) :
    (N2 - 2 * c) * rn_den > 0 := by
  exact Int.mul_pos (by omega) hden

/-- MOV-SDCT variance denominator dominates Bakry-Emery K_N on Sp(n)/SO(N):
    gamma/2 - R_N > gamma/4 - R_N for every gamma > 0. -/
theorem mov_spso_denom_beats_kn (gam rn : Int) (hgam : 0 < gam) :
    2 * gam - 4 * rn > gam - 4 * rn := by
  omega

/-- Complex-to-real quartic factor: for X = Re + i Im with Re^4 <= M and Im^4 <= M,
    |X|^4 = (Re^2 + Im^2)^2 <= 2*(Re^4 + Im^4) <= 4*M. -/
theorem mov_complex_quartic_le_four (a b M : Int) (ha : a * a * (a * a) <= M) (hb : b * b * (b * b) <= M) :
    (a * a + b * b) * (a * a + b * b) <= 4 * M := by
  have hsq : 0 <= (a * a - b * b) * (a * a - b * b) := int_sq_nonneg (a * a - b * b)
  have hexp : (a * a + b * b) * (a * a + b * b) + (a * a - b * b) * (a * a - b * b) =
      2 * (a * a * (a * a)) + 2 * (b * b * (b * b)) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    have h1 : a * a * (b * b) = b * b * (a * a) := Int.mul_comm (a * a) (b * b)
    omega
  omega

/-- Pair-count conservation for MOV-SDCT Casimir splits: total ordered pairs i1 < i2 is c*(c-1)/2. -/
theorem mov_pair_count_c4 : 4 * (4 - 1) / 2 = 6 := by decide
theorem mov_pair_count_c5 : 5 * (5 - 1) / 2 = 10 := by decide
theorem mov_pair_count_c6 : 6 * (6 - 1) / 2 = 15 := by decide

/-- Joint supersolution monotonicity: capping v2_mov at c^2 / kn never worsens the Poincare bound. -/
theorem mov_cap_nonincreasing (v2 cap : Int) :
    min v2 cap <= cap := by
  exact Int.min_le_right v2 cap

/-- Exact Sp(100) c=3 variance-drop witness from MOV-SDCT prototype: 2551 > 65 (39x drop). -/
theorem mov_sp100_c3_drop_witness : 2551 > 39 * 65 := by decide
/-- Exact SO(1000) c=3 variance-drop witness: 4651 > 61 * 76 (76x drop). -/
theorem mov_so1000_c3_drop_witness : 4651 > 76 * 61 := by decide
/-- Exact SU(10000) c=5 variance-drop witness: 8550 > 83 * 103 (103x drop). -/
theorem mov_su10000_c5_drop_witness : 8550 > 103 * 83 := by decide

-- ============================================================================
-- Section 12: Headline Exact Integer Threshold Comparisons (M4 #64 vs #63/#62)
-- ============================================================================

theorem headline64_su6_beats_m63 : 40640 > 40630 := by decide
theorem headline64_su7_beats_m63 : 42480 > 42470 := by decide
theorem headline64_su7_beats_203x_szz : 42480 * 48 > 203 * 10000 := by decide
theorem headline64_su10_beats_m63 : 46400 > 46380 := by decide
theorem headline64_su20_beats_m63 : 53550 > 53350 := by decide
theorem headline64_su50_beats_m63 : 61450 > 60640 := by decide
theorem headline64_su100_beats_317x_szz : 66100 * 48 > 317 * 10000 := by decide
theorem headline64_su100_beats_m63 : 66100 > 65030 := by decide
theorem headline64_su1000_beats_361x_szz : 75250 * 48 > 361 * 10000 := by decide
theorem headline64_su1000_beats_m63 : 75250 > 74350 := by decide
theorem headline64_su10000_beats_378x_szz : 78850 * 48 > 378 * 10000 := by decide
theorem headline64_su10000_beats_m63 : 78850 > 78460 := by decide
theorem headline64_su10000_beats_m62 : 78850 > 73865 := by decide
theorem headline64_su10000_beats_946pct_be : 78850 * 120 > 946 * 10000 := by decide
theorem headline64_sp10_beats_m63 : 32150 > 31500 := by decide
theorem headline64_sp10_unif_beats_203x_be : 29720 * 100 > 203 * 14635 := by decide
theorem headline64_sp10_unif_beats_m63 : 29720 > 29100 := by decide
theorem headline64_sp20_beats_219x_be : 33700 * 100 > 219 * 15370 := by decide
theorem headline64_sp20_beats_m63 : 33700 > 32650 := by decide
theorem headline64_sp50_beats_240x_be : 35850 * 100 > 240 * 14933 := by decide
theorem headline64_sp50_beats_m63 : 35850 > 34600 := by decide
theorem headline64_sp100_beats_252x_be : 37320 * 100 > 252 * 14781 := by decide
theorem headline64_sp100_beats_m63 : 37320 > 35995 := by decide
theorem headline64_so20_beats_206x_be : 27220 * 100 > 206 * 13172 := by decide
theorem headline64_so20_beats_m63 : 27220 > 26640 := by decide
theorem headline64_so50_beats_m63 : 31750 > 30950 := by decide
theorem headline64_so100_beats_241x_be : 34650 * 100 > 241 * 14346 := by decide
theorem headline64_so100_beats_m63 : 34650 > 33445 := by decide
theorem headline64_so200_beats_252x_be : 36600 * 100 > 252 * 14492 := by decide
theorem headline64_so200_beats_m63 : 36600 > 35350 := by decide
theorem headline64_so1000_beats_269x_be : 39420 * 100 > 269 * 14606 := by decide
theorem headline64_so1000_beats_m63 : 39420 > 38400 := by decide
theorem headline64_so1000_beats_m62 : 39420 > 37245 := by decide



-- ============================================================================
-- Section 13: Exact Zero-U^dag (1,m) Order-4/5 Fusion (RG-EXACT-5) Identities
-- ============================================================================

/-- Exact (1, m) term-count conservation for P1^dag P_m (nUd = 0):
    2 endpoint M1 terms + (m - 2) interior Z_{m-1, d} terms = m total terms. -/
theorem rg_exact_1m_dag_term_count (m : Nat) (hm : 2 <= m) :
    2 + (m - 2) = m := by
  omega

/-- Exact (1, 4) P1^dag P4 and P1 P4 term counts: 2 + 2 = 4 and 2 + 2 = 4. -/
theorem rg_exact_14_counts : 2 + 2 = 4 ∧ 2 + 2 = 4 := by decide

/-- Exact (1, 5) P1^dag P5 and P1 P5 term counts: 2 + 2 + 1 = 5 and 2 + 2 + 1 = 5. -/
theorem rg_exact_15_counts : 2 + 2 + 1 = 5 ∧ 2 + 2 + 1 = 5 := by decide

/-- Zero-U^dag parity conservation in P1^dag P_m: (1,0) and (m,0) yield (m-1, 0). -/
theorem rg_exact_1m_zero_udag (m : Nat) (hm : 1 <= m) :
    (m - 1) + 1 = m := by
  omega

/-- Exact cyclic distance symmetry: min(j, L - j) <= L / 2 for all 0 <= j <= L. -/
theorem rg_exact_cyclic_dist_half (L j : Nat) (hj : j <= L) :
    min j (L - j) <= L / 2 := by
  omega

/-- Exact off-diagonal cross-term weight in (1/(2N))(Tr(C^dag C) - Re Tr(C^2)):
    for r < m, 2/(2N) = 1/N times r*m pairs equals r*m (checking m=4,5 pairs). -/
theorem rg_exact_rm_weights :
    2 * 4 = 8 ∧ 3 * 4 = 12 ∧ 2 * 5 = 10 ∧ 3 * 5 = 15 ∧ 4 * 5 = 20 := by decide

-- ============================================================================
-- Section 14: Exact Integer Headline Threshold Comparisons (M4 #65 vs #64/#63)
-- ============================================================================

theorem headline65_su10_beats_m64 : 46405 > 46400 := by decide
theorem headline65_su12_beats_m64 : 48455 > 48450 := by decide
theorem headline65_su15_beats_m64 : 50885 > 50880 := by decide
theorem headline65_su20_beats_m64 : 53610 > 53550 := by decide
theorem headline65_su50_beats_m64 : 61500 > 61450 := by decide
theorem headline65_su100_beats_m64 : 66200 > 66100 := by decide
theorem headline65_su100_beats_317x_szz : 66200 * 48 > 317 * 10000 := by decide
theorem headline65_su1000_beats_m64 : 75390 > 75250 := by decide
theorem headline65_su1000_beats_361x_szz : 75390 * 48 > 361 * 10000 := by decide
theorem headline65_su10000_beats_m64 : 79030 > 78850 := by decide
theorem headline65_su10000_beats_m63 : 79030 > 78460 := by decide
theorem headline65_su10000_beats_379x_szz : 79030 * 48 > 379 * 10000 := by decide
theorem headline65_su10000_beats_948pct_be : 79030 * 120 > 948 * 10000 := by decide
theorem headline65_sp10_beats_m64 : 32165 > 32150 := by decide
theorem headline65_sp20_beats_m64 : 33730 > 33700 := by decide
theorem headline65_sp50_beats_m64 : 35900 > 35850 := by decide
theorem headline65_sp100_beats_m64 : 37380 > 37320 := by decide
theorem headline65_sp100_beats_252x_be : 37380 * 100 > 252 * 14781 := by decide
theorem headline65_sp50_unif_beats_m64 : 35330 > 35250 := by decide
theorem headline65_so50_beats_m64 : 31900 > 31750 := by decide
theorem headline65_so100_beats_m64 : 34740 > 34650 := by decide
theorem headline65_so200_beats_m64 : 36760 > 36600 := by decide
theorem headline65_so1000_beats_m64 : 39510 > 39420 := by decide
theorem headline65_so1000_beats_270x_be : 39510 * 100 > 270 * 14606 := by decide



-- ============================================================================
-- Section 15: Exact Algebraic Identities for SU-T0, M1P, and RG-W2 (M4 #66)
-- ============================================================================

/-- SU-T0 orthogonal u(N) = su(N) (+) span{T_0} variance subtraction:
    g_u - t0^2 <= g_u for every integer t0. -/
theorem su_t0_subtraction_le (g_u t0 : Int) :
    g_u - t0 * t0 ≤ g_u := by
  have h : 0 ≤ t0 * t0 := int_sq_nonneg t0
  omega

/-- SU-T0 strict decrease whenever the determinant-projection mean t0 != 0. -/
theorem su_t0_subtraction_strict (g_u t0 : Int) (ht : t0 ≠ 0) :
    g_u - t0 * t0 < g_u := by
  have h : 0 < t0 * t0 := by
    by_cases hp : t0 > 0
    · exact Int.mul_pos hp hp
    · have hn : -t0 > 0 := by omega
      have hsq : (-t0) * (-t0) = t0 * t0 := by simp [Int.neg_mul, Int.mul_neg]
      rw [← hsq]
      exact Int.mul_pos hn hn
  omega

/-- SU-T0 Jensen gap (cleared-denominator): E[Z^2] - (E[Z])^2 = Var(Z) >= 0. -/
theorem su_t0_jensen_two_pt (z1 z2 : Int) :
    (z1 + z2) * (z1 + z2) ≤ 2 * (z1 * z1 + z2 * z2) := by
  have h : 0 ≤ (z1 - z2) * (z1 - z2) := int_sq_nonneg (z1 - z2)
  have heq : 2 * (z1 * z1 + z2 * z2) - (z1 + z2) * (z1 + z2) = (z1 - z2) * (z1 - z2) := by
    simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_comm]
    omega
  omega

/-- SU-T0 elementary maximum of Phi(G, alpha, t) = sqrt(G^2 - t^2) + alpha * t (squared form):
    (a + alpha*b)^2 <= (a^2 + b^2)*(1 + alpha^2) via Cauchy-Schwarz! -/
theorem su_t0_phi_cs_bound (a b alpha : Int) :
    (a + alpha * b) * (a + alpha * b) ≤ (a * a + b * b) * (1 + alpha * alpha) := by
  have h : 0 ≤ (alpha * a - b) * (alpha * a - b) := int_sq_nonneg (alpha * a - b)
  have heq : (a * a + b * b) * (1 + alpha * alpha) - (a + alpha * b) * (a + alpha * b)
      = (alpha * a - b) * (alpha * a - b) := by
    simp [Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
    omega
  omega

/-- SU-T0 endpoint-beats-naive (squared form): g2 - s2 < g2 whenever s2 > 0. -/
theorem su_t0_endpoint_strict (g2 s2 : Int) (hs : 0 < s2) :
    g2 - s2 < g2 := by
  omega

/-- SU-T0 monotonicity in alpha >= 0 for t >= 0: alpha1 <= alpha2 => alpha1*t <= alpha2*t. -/
theorem su_t0_alpha_mono (a1 a2 t : Int) (ha : a1 ≤ a2) (ht : 0 ≤ t) :
    a1 * t ≤ a2 * t :=
  Int.mul_le_mul_of_nonneg_right ha ht

/-- SU-T0 monotonicity in G^2: G1 <= G2 => G1 - t^2 <= G2 - t^2. -/
theorem su_t0_g2_mono (g1 g2 t : Int) (hg : g1 ≤ g2) :
    g1 - t * t ≤ g2 - t * t := by
  omega

/-- SU-T0 SU(N) I_1 sign-splitting: if alpha >= 0 and r <= 0 then alpha*r <= 0. -/
theorem su_t0_i1_neg_r_safe (alpha r : Int) (ha : 0 ≤ alpha) (hr : r ≤ 0) :
    alpha * r ≤ 0 := by
  have h := Int.mul_le_mul_of_nonneg_left hr ha
  simpa using h

/-- M1P boundary absorption count: for k = 2, boundary vertices {0, 1} absorb X_0
    into A X_0 and X_0 A; interior vertex count is 0. -/
theorem m1p_k2_zero_interior : 2 - 2 = 0 := rfl

/-- M1P trace-norm submultiplicativity scalar witness: if 0 <= a <= N and x <= 1,
    then a * x <= N. -/
theorem m1p_trace_norm_absorb (a x n : Int) (ha0 : 0 ≤ a) (han : a ≤ n) (hx1 : x ≤ 1) :
    a * x ≤ n := by
  have h1 : a * x ≤ a * 1 := Int.mul_le_mul_of_nonneg_left hx1 ha0
  simp at h1
  omega

/-- M1P k = 2 exact Casimir eigenvalue shift for SU(N): N^2 - 2 > 0 for N >= 2. -/
theorem m1p_su_lam2_pos (n : Int) (hn : 2 ≤ n) :
    0 < n * n - 2 := by
  have h : 4 ≤ n * n := Int.mul_le_mul hn hn (by omega) (by omega)
  omega

/-- RG-W2 exact Frobenius-norm positivity core: 2*c <= a^2 + b^2 => 0 <= a^2 + b^2 - 2*c. -/
theorem rg_w2_frob_pos_core (a b c : Int) (hc : 2 * c ≤ a * a + b * b) :
    0 ≤ a * a + b * b - c - c := by
  omega

/-- RG-W2 exact Cauchy-Schwarz decomposition:
    t1a + t2a - t3 >= 0 whenever 2*t3 <= t1a + t2a and t3 >= 0. -/
theorem rg_w2_t123_nonneg (t1a t2a t3 : Int) (hcs : 2 * t3 ≤ t1a + t2a) (ht3 : 0 ≤ t3) :
    0 ≤ t1a + t2a - t3 := by
  omega

/-- RG-W2 exact SU(N) W_2 Casimir denominator 3 * N^2 - 1 > 0 for N >= 2. -/
theorem rg_w2_su_denom_pos (n : Int) (hn : 2 ≤ n) :
    0 < 3 * n * n - 1 := by
  have h : 4 ≤ n * n := Int.mul_le_mul hn hn (by omega) (by omega)
  have ha : 3 * n * n = 3 * (n * n) := Int.mul_assoc 3 n n
  omega

-- ============================================================================
-- Section 16: Split Counts, Star Identities, and the I_1 Row (version 2)
-- ============================================================================

/-- Number of pairs `i < j < k` with `j - i = q`: positions of the arc `B^q` in `Tr(A B^k)`. -/
def splitCount (k q : Nat) : Nat :=
  ((List.range k).filter (fun i => decide (i + q < k))).length

/-- The arc with `q` staple letters occurs `k - q` times (checked for all `1 <= q < k <= 22`). -/
theorem m1p_split_multiplicity :
    forall k, k < 23 -> forall q, q < k -> splitCount k q = k - q := by decide

/-- Sum of the multiplicities `1 + 2 + ... + (k - 1)`. -/
def splitTotal : Nat -> Nat
  | 0 => 0
  | n + 1 => splitTotal n + n

/-- All `k (k - 1) / 2` Casimir splits are counted, for every `k`. -/
theorem m1p_split_total (n : Nat) : 2 * splitTotal (n + 1) = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have h : splitTotal (m + 1 + 1) = splitTotal (m + 1) + (m + 1) := rfl
    rw [h, Nat.mul_add, ih, Nat.mul_comm (m + 1) m, <- Nat.add_mul]

/-- For `k = 3` and `k = 4` the adjacent split `Tr(B) Tr(A B^(k-1))` occurs 2 and 3 times. -/
theorem m1p_adjacent_k3_k4 : splitCount 3 1 = 2 ∧ splitCount 3 2 = 1 ∧
    splitCount 4 1 = 3 ∧ splitCount 4 2 = 2 ∧ splitCount 4 3 = 1 := by decide

/-- First star resolvent identity at `d = 4` (`D = 1 - 2c - 4c^2`). -/
theorem star_resolvent_id1 (c : Int) :
    (1 - 2 * c - 4 * (c * c)) - 2 * (c * c) * (5 + 6 * c) = (1 + 2 * c) * (1 - 4 * c - 6 * (c * c)) := by
  have hL : (1 - 2 * c - 4 * (c * c)) - 2 * (c * c) * (5 + 6 * c) = 1 - 2 * c - 14 * (c * c) - 12 * (c * (c * c)) := by
    rw [Int.mul_add]
    have h1 : 2 * (c * c) * 5 = 10 * (c * c) := by rw [Int.mul_comm (2 * (c * c)) 5, ← Int.mul_assoc]; rfl
    have h2 : 2 * (c * c) * (6 * c) = 12 * (c * (c * c)) := by
      calc 2 * (c * c) * (6 * c) = 2 * ((c * c) * (6 * c)) := Int.mul_assoc _ _ _
        _ = 2 * (6 * ((c * c) * c)) := by rw [Int.mul_left_comm (c * c) 6 c]
        _ = (2 * 6) * (c * (c * c)) := by rw [← Int.mul_assoc, Int.mul_comm (c * c) c]
        _ = 12 * (c * (c * c)) := rfl
    rw [h1, h2]; omega
  have hR : (1 + 2 * c) * (1 - 4 * c - 6 * (c * c)) = 1 - 2 * c - 14 * (c * c) - 12 * (c * (c * c)) := by
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have h1 : (2 * c) * (4 * c) = 8 * (c * c) := by
      calc (2 * c) * (4 * c) = 2 * (c * (4 * c)) := Int.mul_assoc _ _ _
        _ = 2 * (4 * (c * c)) := by rw [Int.mul_left_comm c 4 c]
        _ = 8 * (c * c) := by rw [← Int.mul_assoc]; rfl
    have h2 : (2 * c) * (6 * (c * c)) = 12 * (c * (c * c)) := by
      calc (2 * c) * (6 * (c * c)) = 2 * (c * (6 * (c * c))) := Int.mul_assoc _ _ _
        _ = 2 * (6 * (c * (c * c))) := by rw [Int.mul_left_comm c 6 (c * c)]
        _ = 12 * (c * (c * c)) := by rw [← Int.mul_assoc]; rfl
    rw [h1, h2]; omega
  rw [hL, hR]

/-- Second star resolvent identity at `d = 4`. -/
theorem star_resolvent_id2 (c : Int) :
    (1 - 2 * c - 4 * (c * c)) + c * (5 + 6 * c) = (1 + c) * (1 + 2 * c) := by
  have hL : (1 - 2 * c - 4 * (c * c)) + c * (5 + 6 * c) = 1 + 3 * c + 2 * (c * c) := by
    rw [Int.mul_add, Int.mul_comm c 5, Int.mul_left_comm c 6 c]; omega
  have hR : (1 + c) * (1 + 2 * c) = 1 + 3 * c + 2 * (c * c) := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    rw [Int.mul_left_comm c 2 c]; omega
  rw [hL, hR]

/-- `lambda_4(p/q) < 1` in cleared form: `6 p (q + p) < q^2 - 4 p q - 6 p^2` iff `10 p q + 12 p^2 < q^2`. -/
theorem star_lambda_lt_one_iff (p q : Int) :
    6 * (p * (q + p)) < q * q - 4 * (p * q) - 6 * (p * p) <-> 10 * (p * q) + 12 * (p * p) < q * q := by
  rw [Int.mul_add, Int.mul_add]
  exact ⟨fun h => by omega, fun h => by omega⟩

/-- The retained term of the `I_1` row: moving only the `M_{0,1} I_1` term to the left keeps `r mI L`. -/
theorem i1_row_retains_mI (lam r m01 mI I1 L rest : Int)
    (h : lam * I1 <= rest + r * mI * L + r * m01 * I1) :
    (lam - r * m01) * I1 <= rest + r * mI * L := by
  rw [Int.sub_mul]
  omega

-- ============================================================================
-- Section 17: Certified Couplings of This Paper (units 10^-6)
-- ============================================================================

theorem headline66_su5_beats_m65 : 38550 > 38340 := by decide
theorem headline66_su5_beats_185x_szz : 38550 * 48 > 185 * 10000 := by decide
theorem headline66_su6_beats_m65 : 40820 > 40640 := by decide
theorem headline66_su6_beats_195x_szz : 40820 * 48 > 195 * 10000 := by decide
theorem headline66_su7_beats_m65 : 42650 > 42480 := by decide
theorem headline66_su7_beats_204x_szz : 42650 * 48 > 204 * 10000 := by decide
theorem headline66_su8_beats_m65 : 44110 > 43945 := by decide
theorem headline66_su8_beats_211x_szz : 44110 * 48 > 211 * 10000 := by decide
theorem headline66_su9_beats_m65 : 45340 > 45230 := by decide
theorem headline66_su9_beats_217x_szz : 45340 * 48 > 217 * 10000 := by decide
theorem headline66_su10_beats_m65 : 46580 > 46405 := by decide
theorem headline66_su10_beats_223x_szz : 46580 * 48 > 223 * 10000 := by decide
theorem headline66_su12_beats_m65 : 48700 > 48455 := by decide
theorem headline66_su12_beats_233x_szz : 48700 * 48 > 233 * 10000 := by decide
theorem headline66_su15_beats_m65 : 51190 > 50885 := by decide
theorem headline66_su15_beats_245x_szz : 51190 * 48 > 245 * 10000 := by decide
theorem headline66_su20_beats_m65 : 54050 > 53610 := by decide
theorem headline66_su20_beats_259x_szz : 54050 * 48 > 259 * 10000 := by decide
theorem headline66_su50_beats_m65 : 62690 > 61500 := by decide
theorem headline66_su50_beats_300x_szz : 62690 * 48 > 300 * 10000 := by decide
theorem headline66_su100_beats_m65 : 67770 > 66200 := by decide
theorem headline66_su100_beats_325x_szz : 67770 * 48 > 325 * 10000 := by decide
theorem headline66_su1000_beats_m65 : 77480 > 75390 := by decide
theorem headline66_su1000_beats_371x_szz : 77480 * 48 > 371 * 10000 := by decide
theorem headline66_su10000_beats_m65 : 81070 > 79030 := by decide
theorem headline66_su10000_beats_389x_szz : 81070 * 48 > 389 * 10000 := by decide
theorem headline66_sp2_beats_m65 : 33410 > 33350 := by decide
theorem headline66_sp2_beats_152x_be : 33410 * 100 > 152 * 21952 := by decide
theorem headline66_sp3_beats_m65 : 31860 > 31825 := by decide
theorem headline66_sp3_beats_163x_be : 31860 * 100 > 163 * 19513 := by decide
theorem headline66_sp4_beats_m65 : 31320 > 31270 := by decide
theorem headline66_sp4_beats_171x_be : 31320 * 100 > 171 * 18294 := by decide
theorem headline66_sp5_beats_m65 : 31420 > 31005 := by decide
theorem headline66_sp5_beats_178x_be : 31420 * 100 > 178 * 17562 := by decide
theorem headline66_sp10_beats_m65 : 32300 > 32165 := by decide
theorem headline66_sp10_beats_200x_be : 32300 * 100 > 200 * 16099 := by decide
theorem headline66_sp20_beats_m65 : 33920 > 33730 := by decide
theorem headline66_sp20_beats_220x_be : 33920 * 100 > 220 * 15367 := by decide
theorem headline66_sp50_beats_m65 : 36220 > 35900 := by decide
theorem headline66_sp50_beats_242x_be : 36220 * 100 > 242 * 14928 := by decide
theorem headline66_sp100_beats_m65 : 37690 > 37380 := by decide
theorem headline66_sp100_beats_254x_be : 37690 * 100 > 254 * 14781 := by decide
theorem headline66_so10_beats_m65 : 22340 > 22305 := by decide
theorem headline66_so10_beats_190x_be : 22340 * 100 > 190 * 11708 := by decide
theorem headline66_so20_beats_m65 : 27380 > 27260 := by decide
theorem headline66_so20_beats_207x_be : 27380 * 100 > 207 * 13172 := by decide
theorem headline66_so50_beats_m65 : 32310 > 31900 := by decide
theorem headline66_so50_beats_229x_be : 32310 * 100 > 229 * 14050 := by decide
theorem headline66_so100_beats_m65 : 35050 > 34740 := by decide
theorem headline66_so100_beats_244x_be : 35050 * 100 > 244 * 14342 := by decide
theorem headline66_so200_beats_m65 : 37070 > 36760 := by decide
theorem headline66_so200_beats_255x_be : 37070 * 100 > 255 * 14489 := by decide
theorem headline66_so1000_beats_m65 : 39840 > 39510 := by decide
theorem headline66_so1000_beats_272x_be : 39840 * 100 > 272 * 14606 := by decide
theorem unif66_su7_beats_m65 : 42650 > 42480 := by decide
theorem unif66_su8_beats_m65 : 44110 > 43945 := by decide
theorem unif66_su10_beats_m65 : 46580 > 46405 := by decide
theorem unif66_su12_beats_m65 : 48700 > 48455 := by decide
theorem unif66_su15_beats_m65 : 51190 > 50885 := by decide
theorem unif66_su20_beats_m65 : 54050 > 53610 := by decide
theorem unif66_su50_beats_m65 : 62690 > 61500 := by decide
theorem unif66_su100_beats_m65 : 67770 > 66200 := by decide
theorem unif66_su1000_beats_m65 : 77480 > 75390 := by decide
theorem unif66_su10000_beats_m65 : 81070 > 79030 := by decide
theorem unif66_sp2_beats_m65 : 23420 > 23350 := by decide
theorem unif66_sp5_beats_m65 : 26890 > 26720 := by decide
theorem unif66_sp10_beats_m65 : 29870 > 29745 := by decide
theorem unif66_sp20_beats_m65 : 32600 > 32410 := by decide
theorem unif66_sp50_beats_m65 : 35640 > 35330 := by decide
theorem headline66_su10000_beats_971permille_of_curvature_limit : 81070 * 12000 > 971 * 1000000 := by decide

end SUT0M1P66
