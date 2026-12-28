/-
  M4 Paper #30 - Pure-Init Lean 4.36.0 arithmetic and combinatorics
  Author: Lluis Eriksson
  Target: Anisotropic Lattice Yang-Mills (arXiv:2611.39042v1, Hao Shen, Nov 2026)

  Some entries (gf_fixed_point_all_r, four_k_lt_two_times_odd,
  discrete_stokes_2x2) are elementary algebraic/ring identities included as
  building blocks; all public theorems are audited in AuditAxioms.lean.
  Analytic measure-theoretic steps (Haar integration, discrete Poincare
  existence/uniqueness, Kotecky-Preiss convergence, Dobrushin uniqueness,
  Bakry-Emery LSI, weak convergence) are proved analytically in the paper
  and are not formalized here.
-/

namespace M4Paper30

-- =========================================================================
-- 1. Telephone Numbers & All-Dimension Matching Dichotomy Combinatorics
-- =========================================================================

/-- Number of matchings (including empty matching) of the complete graph K_n. -/
def telephone : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => telephone (n + 1) + (n + 1) * telephone n

theorem telephone_3 : telephone 3 = 4 := rfl
theorem telephone_4 : telephone 4 = 10 := rfl
theorem telephone_5 : telephone 5 = 26 := rfl
theorem telephone_6 : telephone 6 = 76 := rfl
theorem telephone_7 : telephone 7 = 232 := rfl
theorem telephone_8 : telephone 8 = 764 := rfl
theorem telephone_9 : telephone 9 = 2620 := rfl
theorem telephone_10 : telephone 10 = 9496 := rfl

theorem telephone_mono : ∀ n : Nat, telephone n ≤ telephone (n + 1)
  | 0 => Nat.le_refl 1
  | n + 1 => by
      change telephone (n + 1) ≤ telephone (n + 1) + (n + 1) * telephone n
      exact Nat.le_add_right _ _

/-- Number of edges in K_n: C(n, 2) = n*(n-1)/2. -/
def numEdges (n : Nat) : Nat := n * (n - 1) / 2

theorem numEdges_step (n : Nat) : numEdges (n + 1) = numEdges n + n := by
  unfold numEdges
  have h1 : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
        calc (k + 2) * (k + 1)
            = (k + 1) * (k + 1) + 1 * (k + 1) := Nat.add_mul (k + 1) 1 (k + 1)
          _ = ((k + 1) * k + (k + 1)) + (k + 1) := by rw [Nat.mul_succ, Nat.one_mul]
          _ = (k + 1) * k + 2 * (k + 1) := by omega
      exact this
  rw [h1]
  exact Nat.add_mul_div_left _ _ (by omega : 0 < 2)

private theorem pow2_ge_succ : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by omega
  | n + 1 => by
      have ih := pow2_ge_succ n
      rw [Nat.pow_succ]
      omega

/-- Strict inequality: for every n >= 3, T(n) < 2^C(n,2). -/
theorem matching_count_lt_total : ∀ n : Nat, 3 ≤ n → telephone n < 2 ^ numEdges n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | n + 4, _ => by
      have ih1 : telephone (n + 3) < 2 ^ numEdges (n + 3) :=
        matching_count_lt_total (n + 3) (by omega)
      have hm : telephone (n + 2) ≤ telephone (n + 3) := telephone_mono (n + 2)
      have he : numEdges (n + 4) = numEdges (n + 3) + (n + 3) := numEdges_step (n + 3)
      have htel : telephone (n + 4) = telephone (n + 3) + (n + 3) * telephone (n + 2) := rfl
      rw [htel, he, Nat.pow_add]
      have h1 : telephone (n + 3) + (n + 3) * telephone (n + 2)
          ≤ (n + 4) * telephone (n + 3) := by
        have hmul : (n + 3) * telephone (n + 2) ≤ (n + 3) * telephone (n + 3) :=
          Nat.mul_le_mul_left _ hm
        have heq : (n + 4) * telephone (n + 3) = telephone (n + 3) + (n + 3) * telephone (n + 3) := by
          rw [show n + 4 = (n + 3) + 1 by omega, Nat.succ_mul]
          omega
        omega
      have h2 : n + 4 ≤ 2 ^ (n + 3) := pow2_ge_succ (n + 3)
      have h3 : (n + 4) * telephone (n + 3) < (n + 4) * 2 ^ numEdges (n + 3) :=
        Nat.mul_lt_mul_of_pos_left ih1 (by omega)
      have h4 : (n + 4) * 2 ^ numEdges (n + 3) ≤ 2 ^ (n + 3) * 2 ^ numEdges (n + 3) :=
        Nat.mul_le_mul_right _ h2
      have h5 : 2 ^ (n + 3) * 2 ^ numEdges (n + 3) = 2 ^ numEdges (n + 3) * 2 ^ (n + 3) :=
        Nat.mul_comm _ _
      omega

-- =========================================================================
-- 2. Generating-Function Fixed-Point Identity for All Regularity Parameters
-- =========================================================================

/-- Integer-cleared form of z_0 * (1 + S_0)^r = S_0 for z_0 = (r-1)^(r-1)/r^r, S_0 = 1/(r-1). -/
theorem gf_fixed_point_all_r (r : Nat) (hr : 2 ≤ r) :
    ((r - 1) ^ (r - 1)) * (r ^ r) * (r - 1) = (r ^ r) * ((r - 1) ^ r) := by
  have h : (r - 1) ^ (r - 1) * (r - 1) = (r - 1) ^ r := by
    obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Nat.pow_succ]
  calc (r - 1) ^ (r - 1) * r ^ r * (r - 1)
      = r ^ r * ((r - 1) ^ (r - 1) * (r - 1)) := by
          rw [Nat.mul_right_comm, Nat.mul_comm]
    _ = r ^ r * (r - 1) ^ r := by rw [h]

/-- Integer-cleared check of z_0 * (1 + S_0)^6 = 5/16 at r = 5 (z_0 = 256/3125, S_0 = 1/4). -/
theorem gf_eval_ratio_d6_arith : 16 * 256 * (5 ^ 6) = 5 * 3125 * (4 ^ 6) := by decide

-- =========================================================================
-- 3. Exact Factorial Dominance Identities for Bessel-Ratio Majorants
-- =========================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_mul_le_fact_add : ∀ a b : Nat, fact a * fact b ≤ fact (a + b)
  | a, 0 => by simp [fact]
  | a, b + 1 => by
      have ih := fact_mul_le_fact_add a b
      have h1 : a + (b + 1) = (a + b) + 1 := by omega
      rw [h1]
      change fact a * ((b + 1) * fact b) ≤ (a + b + 1) * fact (a + b)
      have h2 : fact a * ((b + 1) * fact b) = (b + 1) * (fact a * fact b) := by
        rw [Nat.mul_left_comm]
      rw [h2]
      exact Nat.mul_le_mul (by omega : b + 1 ≤ a + b + 1) ih

theorem su2_bessel_denom_dom (k : Nat) : ∀ m : Nat,
    fact (k + 1) * fact (m + 1) ≤ fact (k + 1 + m)
  | 0 => by simp [fact]
  | m + 1 => by
      have ih := su2_bessel_denom_dom k m
      have h1 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
      rw [h1]
      change fact (k + 1) * ((m + 2) * fact (m + 1)) ≤ (k + 1 + m + 1) * fact (k + 1 + m)
      have h2 : fact (k + 1) * ((m + 2) * fact (m + 1)) = (m + 2) * (fact (k + 1) * fact (m + 1)) := by
        rw [Nat.mul_left_comm]
      rw [h2]
      exact Nat.mul_le_mul (by omega : m + 2 ≤ k + 1 + m + 1) ih

-- =========================================================================
-- 4. All-s Cube-by-Exponential Bounds & Explicit 3D Constant D3 = 92160
-- =========================================================================

private theorem cube_expand_num (s b : Nat) :
    (s + b) ^ 3 = s * s * s + (3 * b) * (s * s) + (3 * b * b) * s + b * b * b := by
  have h1 : (s + b) ^ 3 = (s + b) * (s + b) * (s + b) := by
    simp [Nat.pow_succ, Nat.pow_zero]
  rw [h1]
  simp only [Nat.mul_add, Nat.add_mul]
  have e2 : s * s * b = b * (s * s) := Nat.mul_comm (s * s) b
  have e3 : s * b * s = b * (s * s) := by
    rw [Nat.mul_right_comm, Nat.mul_comm]
  have e4 : b * s * s = b * (s * s) := Nat.mul_assoc b s s
  have e5 : s * b * b = b * b * s := by
    rw [Nat.mul_right_comm, Nat.mul_comm s b, Nat.mul_right_comm]
  have e6 : b * s * b = b * b * s := Nat.mul_right_comm b s b
  rw [e2, e3, e4, e5, e6]
  simp only [Nat.mul_assoc]
  omega

theorem cube_bound_s_plus_1 : ∀ s : Nat, 1 ≤ s → (s + 1) ^ 3 ≤ 8 * 4 ^ (s - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | s + 4, _ => by
      have ih := cube_bound_s_plus_1 (s + 3) (by omega)
      have hstep : (s + 5) ^ 3 ≤ 4 * (s + 4) ^ 3 := by
        rw [cube_expand_num s 5, cube_expand_num s 4]
        simp only [Nat.mul_add]
        have h3 : s * s * s ≤ 4 * (s * s * s) := Nat.le_mul_of_pos_left _ (by omega)
        have h2 : 3 * 5 * (s * s) ≤ 4 * (3 * 4 * (s * s)) := by
          rw [show 4 * (3 * 4 * (s * s)) = 48 * (s * s) by rw [show 3 * 4 = 12 from rfl, ← Nat.mul_assoc]]
          rw [show 3 * 5 * (s * s) = 15 * (s * s) from rfl]
          exact Nat.mul_le_mul_right (s * s) (by omega)
        have h1 : 3 * 5 * 5 * s ≤ 4 * (3 * 4 * 4 * s) := by
          rw [show 4 * (3 * 4 * 4 * s) = 192 * s by rw [show 3 * 4 * 4 = 48 from rfl, ← Nat.mul_assoc]]
          rw [show 3 * 5 * 5 * s = 75 * s from rfl]
          exact Nat.mul_le_mul_right s (by omega)
        omega
      have hrew : s + 4 + 1 = s + 5 := by omega
      have hrew2 : s + 3 + 1 = s + 4 := by omega
      rw [hrew]
      rw [hrew2] at ih
      calc (s + 5) ^ 3
          ≤ 4 * (s + 4) ^ 3 := hstep
        _ ≤ 4 * (8 * 4 ^ (s + 2)) := Nat.mul_le_mul_left 4 ih
        _ = 8 * (4 ^ (s + 2) * 4) := by rw [Nat.mul_left_comm, Nat.mul_comm 4 (4 ^ (s + 2))]
        _ = 8 * 4 ^ (s + 3) := by rw [← Nat.pow_succ]

theorem cube_bound_2s_plus_1 : ∀ s : Nat, 1 ≤ s → (2 * s + 1) ^ 3 ≤ 27 * 5 ^ (s - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | s + 4, _ => by
      have ih := cube_bound_2s_plus_1 (s + 3) (by omega)
      have hstep : (2 * s + 9) ^ 3 ≤ 5 * (2 * s + 7) ^ 3 := by
        rw [cube_expand_num (2 * s) 9, cube_expand_num (2 * s) 7]
        simp only [Nat.mul_add]
        have h3 : 2 * s * (2 * s) * (2 * s) ≤ 5 * (2 * s * (2 * s) * (2 * s)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h2 : 3 * 9 * (2 * s * (2 * s)) ≤ 5 * (3 * 7 * (2 * s * (2 * s))) := by
          rw [show 5 * (3 * 7 * (2 * s * (2 * s))) = 105 * (2 * s * (2 * s)) by rw [show 3 * 7 = 21 from rfl, ← Nat.mul_assoc]]
          rw [show 3 * 9 * (2 * s * (2 * s)) = 27 * (2 * s * (2 * s)) from rfl]
          exact Nat.mul_le_mul_right (2 * s * (2 * s)) (by omega)
        have h1 : 3 * 9 * 9 * (2 * s) ≤ 5 * (3 * 7 * 7 * (2 * s)) := by
          rw [show 5 * (3 * 7 * 7 * (2 * s)) = 735 * (2 * s) by rw [show 3 * 7 * 7 = 147 from rfl, ← Nat.mul_assoc]]
          rw [show 3 * 9 * 9 * (2 * s) = 243 * (2 * s) from rfl]
          exact Nat.mul_le_mul_right (2 * s) (by omega)
        omega
      have hrew : 2 * (s + 4) + 1 = 2 * s + 9 := by omega
      have hrew2 : 2 * (s + 3) + 1 = 2 * s + 7 := by omega
      rw [hrew]
      rw [hrew2] at ih
      calc (2 * s + 9) ^ 3
          ≤ 5 * (2 * s + 7) ^ 3 := hstep
        _ ≤ 5 * (27 * 5 ^ (s + 2)) := Nat.mul_le_mul_left 5 ih
        _ = 27 * (5 ^ (s + 2) * 5) := by rw [Nat.mul_left_comm, Nat.mul_comm 5 (5 ^ (s + 2))]
        _ = 27 * 5 ^ (s + 3) := by rw [← Nat.pow_succ]

theorem d3_chain_step_bound : 12 * 8 * 27 ≤ 48 * 48 * 20 := by decide
theorem d3_explicit_arith : 2 * 48 * 48 * 20 = 92160 := by decide
theorem d0_shen_vs_d3_ratio_arith : (2 * 48 * 48 * 81 * 81) * 20 = 92160 * 6561 := by decide
/-- Section 5 has a factor 3^n times the number of orientations. At n = 3
    the resulting constant agrees with Lemma 4.2 (see also Shen, p. 15). -/
theorem d3_shen_sec5_vs_d3_ratio_arith :
    2 * (16 * numEdges 3)^2 * (3^3 * numEdges 3)^2 * 20 = 92160 * 6561 := by decide
theorem u1_vs_d3_replica_ratio_arith : 737280 * 5 = 150 * 24576 := by decide
theorem su3_replica_ratio_arith : 4 * 4976640 = 3 * 6635520 := by decide

-- =========================================================================
-- 5. All-n Bakry-Emery Linear O(1/n) Dominance & Odd-SO Arithmetic Check
-- =========================================================================

def unpairedPairs (n : Nat) : Nat := numEdges n - n / 2

theorem unpaired_4 : unpairedPairs 4 = 4 := rfl
theorem unpaired_5 : unpairedPairs 5 = 8 := rfl
theorem unpaired_6 : unpairedPairs 6 = 12 := rfl
theorem unpaired_7 : unpairedPairs 7 = 18 := rfl
theorem unpaired_8 : unpairedPairs 8 = 24 := rfl

theorem unpaired_pos_all_ge_4 : ∀ n : Nat, 4 ≤ n → 0 < unpairedPairs n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
      have ih := unpaired_pos_all_ge_4 (n + 4) (by omega)
      unfold unpairedPairs at ih ⊢
      have he := numEdges_step (n + 4)
      rw [he]
      omega

/-- For all even n = 2k (k >= 2), true Hessian coeff 128k - 192 <= quadratic 32k(k-1). -/
theorem be_even_linear_le_quadratic (k : Nat) (hk : 2 ≤ k) :
    128 * k - 192 ≤ 32 * k * (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : 128 * (m + 2) - 192 = 128 * m + 64 := by omega
  have h2 : 32 * (m + 2) * (m + 2 - 1) = 32 * m * m + 96 * m + 64 := by
    have hs : m + 2 - 1 = m + 1 := by omega
    rw [hs]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    have e : m * 32 = 32 * m := Nat.mul_comm m 32
    omega
  rw [h1, h2]
  have hsq : 32 * m ≤ 32 * m * m := by
    cases m with
    | zero => simp
    | succ j =>
      have : 1 ≤ j + 1 := by omega
      calc 32 * (j + 1) = 32 * (j + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ 32 * (j + 1) * (j + 1) := Nat.mul_le_mul_left _ this
  omega

/-- For all odd n = 2k+1 (k >= 2), true W-variable Hessian coeff 128k - 144 <= quadratic 32k^2. -/
theorem be_odd_linear_le_quadratic (k : Nat) (hk : 2 ≤ k) :
    128 * k - 144 ≤ 32 * k * k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : 128 * (m + 2) - 144 = 128 * m + 112 := by omega
  have h2 : 32 * (m + 2) * (m + 2) = 32 * m * m + 128 * m + 128 := by
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  rw [h1, h2]
  omega

/-- For all odd n = 2k+1 (k >= 2), vertical-link Hessian coeff 24k - 16 <= W-variable coeff 128k - 144. -/
theorem be_odd_Q_le_W (k : Nat) (hk : 2 ≤ k) :
    24 * k - 16 ≤ 128 * k - 144 := by
  omega

/-- Pure arithmetic inequality: 4k < 2(2k+1) for all k >= 1 (compare odd SO(2k+1) diameter 4k to 2*dim). -/
theorem four_k_lt_two_times_odd (k : Nat) : 4 * k < 2 * (2 * k + 1) := by
  omega

/-- Strict monotonicity of c_asym(N) = (N^2-1)/(2N^2) for all N >= 2 (cross-multiplied). -/
theorem su_asym_strictly_increasing (N : Nat) (hN : 2 ≤ N) :
    (N * N - 1) * (2 * (N + 1) * (N + 1)) < ((N + 1) * (N + 1) - 1) * (2 * N * N) := by
  have h1 : 1 ≤ N * N := by
    have : 2 * 2 ≤ N * N := Nat.mul_le_mul hN hN
    omega
  have h2 : 1 ≤ (N + 1) * (N + 1) := by
    have : 1 ≤ N + 1 := by omega
    have : 1 * 1 ≤ (N + 1) * (N + 1) := Nat.mul_le_mul this this
    omega
  have hlt : N * N < (N + 1) * (N + 1) := by
    have : (N + 1) * (N + 1) = N * N + 2 * N + 1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_succ]; omega
    omega
  have lhs_eq : (N * N - 1) * (2 * (N + 1) * (N + 1)) + 2 * (N + 1) * (N + 1)
      = 2 * (N * N) * ((N + 1) * (N + 1)) := by
    rw [show 2 * (N * N) * ((N + 1) * (N + 1)) = (N * N) * (2 * (N + 1) * (N + 1)) by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
    rw [← Nat.succ_mul]
    have : (N * N - 1).succ = N * N := by omega
    rw [this]
  have rhs_eq : ((N + 1) * (N + 1) - 1) * (2 * N * N) + 2 * N * N
      = 2 * (N * N) * ((N + 1) * (N + 1)) := by
    rw [show 2 * (N * N) * ((N + 1) * (N + 1)) = ((N + 1) * (N + 1)) * (2 * N * N) by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]]
    rw [← Nat.succ_mul]
    have : ((N + 1) * (N + 1) - 1).succ = (N + 1) * (N + 1) := by omega
    rw [this]
  have h2lt : 2 * N * N < 2 * (N + 1) * (N + 1) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  omega

-- =========================================================================
-- 6. Exact Discrete Stokes / Poincare Identity on a 2x2 Grid (Z-valued)
-- =========================================================================

theorem discrete_stokes_2x2
    (m00 m10 m01 m11 : Int)
    (hx00 hx10 hx01 hx11 hx02 hx12 : Int)
    (hy00 hy10 hy20 hy01 hy11 hy21 : Int) :
    (m00) * hx00 + (m10) * hx10 +
    (m01 - m00) * hx01 + (m11 - m10) * hx11 +
    (-m01) * hx02 + (-m11) * hx12 +
    (-m00) * hy00 + (m00 - m10) * hy10 + (m10) * hy20 +
    (-m01) * hy01 + (m01 - m11) * hy11 + (m11) * hy21
    =
    m00 * (hx00 + hy10 - hx01 - hy00) +
    m10 * (hx10 + hy20 - hx11 - hy10) +
    m01 * (hx01 + hy11 - hx02 - hy01) +
    m11 * (hx11 + hy21 - hx12 - hy11) := by
  simp [Int.mul_add, Int.add_mul, Int.sub_eq_add_neg, Int.neg_mul, Int.mul_neg]
  omega

-- =========================================================================
-- 7. Rational Polynomial Certificate Checks (Final Inequalities Only)
--    Derivations of eta, g2, x from exp/Bessel are certified in Layer 1
--    (scripts/verify_zero_float.py), not in Lean.
-- =========================================================================

/-- Checks (5/4) * x^4 / (1 - x) <= 1/250 at rational upper bound x = 222472/10^6. -/
theorem u1_kp_poly_check_1_150 :
    250 * 5 * (222472 ^ 4) ≤ 4 * (1000000 - 222472) * (1000000 ^ 3) := by decide

/-- Checks (5/4) * x^4 / (1 - x) <= 1/250 at rational upper bound x = 183244/10^6 (for beta=1/300, r=3/2). -/
theorem u1_kp_poly_check_1_300 :
    250 * 5 * (183244 ^ 4) ≤ 4 * (1000000 - 183244) * (1000000 ^ 3) := by decide

/-- Checks (6/4)^2 = 9/4 < sum_{j=0}^5 (9/10)^j / j! (lower bound for exp(9/10), proving f(5) < f(4)). -/
theorem u1_exp09_taylor5_gt_9_4 :
    9 * (120 * 100000) <
    4 * (120 * 100000 + 108 * 100000 + 486 * 10000 + 1458 * 1000 + 32805 * 10 + 59049) := by decide

/-- Checks (7/5)^2 < sum_{j=0}^5 (9/10)^j / j! (lower bound for exp(9/10), proving f(L+1) < f(L) for L >= 5). -/
theorem u1_exp09_taylor5_gt_49_25 :
    49 * (120 * 100000) <
    25 * (120 * 100000 + 108 * 100000 + 486 * 10000 + 1458 * 1000 + 32805 * 10 + 59049) := by decide

/-- Checks (5/4) * x^4 / (1 - x) <= 1/5 at rational upper bound x = 522617/10^6 (SU(N), r=1/20, t=1/60). -/
theorem sun_kp_poly_check_1_60 :
    5 * 5 * (522617 ^ 4) ≤ 4 * (1000000 - 522617) * (1000000 ^ 3) := by decide

/-- Checks (5/4) * x^4 / (1 - x) <= 1/5 at rational upper bound x = 522448/10^6 (SU(2) exact L2, r=1/20, b=1/60). -/
theorem su2_kp_poly_check_1_60 :
    5 * 5 * (522448 ^ 4) ≤ 4 * (1000000 - 522448) * (1000000 ^ 3) := by decide

end M4Paper30
