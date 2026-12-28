/-
  M4Paper29.lean -- Pure-Init Lean 4.36.0 integer and cleared-denominator
  polynomial/rational arithmetic checks for M4 Paper #29.
  Scope: checks Nat/Int inequalities and polynomial identities only;
  Lie-theoretic Casimir derivations, real-analytic/Riemannian/OS proofs,
  and Bessel series convergence reside in Sections 2-5 of the paper.

  Zero Mathlib, zero sorry, zero Classical.choice, zero native_decide,
  zero Lean.ofReduceBool.
-/

namespace M4Paper29

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with hx | hx
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hnx hnx
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

/-- 1. Exact Casimir-to-rank strict cancellation for SU(N) fundamental rep:
       C_2(fund) / N = (N^2 - 1) / N^2 < 1 for all N >= 2. -/
theorem casimir_over_rank_su (N : Nat) (hN : 2 ≤ N) :
    N * N - 1 < N * N := by
  have h1 : 1 ≤ N * N := by
    have : 2 * 2 ≤ N * N := Nat.mul_le_mul hN hN
    omega
  omega

/-- 2. Exact N-independent k-string Casimir bound for SU(N) antisymmetric reps:
       C_2(Lambda^k) / N = k(N - k)(N + 1) / N^2 <= k for all N >= 2, 1 <= k <= N - 1. -/
theorem casimir_kstring_su (N k : Nat) (_hN : 2 ≤ N) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ N) :
    k * (N - k) * (N + 1) ≤ k * (N * N) := by
  have hcore : (N - k) * (N + 1) ≤ N * N := by
    have hsub : N - k + k = N := Nat.sub_add_cancel (by omega)
    have hmul : (N - k) * (N + 1) + k * (N + 1) = N * (N + 1) := by
      rw [← Nat.add_mul, hsub]
    have hkn : N ≤ k * (N + 1) := by
      have : 1 * (N + 1) ≤ k * (N + 1) := Nat.mul_le_mul_right (N + 1) hk1
      omega
    have hnn : N * (N + 1) = N * N + N := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have := Nat.mul_le_mul_left k hcore
  simpa [Nat.mul_assoc] using this

/-- 3. Exact Casimir-to-rank bound for SO(2N) and Sp(N) fundamental representations. -/
theorem casimir_over_rank_so_sp (N : Nat) (hN : 1 ≤ N) :
    2 * N - 1 < 4 * N ∧ 2 * N + 1 < 4 * N := by
  exact ⟨by omega, by omega⟩

/-- 4. Exact periodic-torus boundary domination identity over Int. -/
theorem torus_boundary_geom_mean_identity (u v m : Int) :
    (u * u + v * v + 2 * m * u * v) * (u * u + v * v + 2 * m * u * v) -
    (2 * u * u + 2 * m * u * v) * (2 * v * v + 2 * m * u * v) =
    (u * u - v * v) * (u * u - v * v) := by
  have hgen : ∀ A B C : Int,
      (A + B + C) * (A + B + C) - (2 * A + C) * (2 * B + C) = (A - B) * (A - B) := by
    intro A B C
    have e1 : (A + B + C) * (A + B + C) =
        A * A + B * B + C * C + 2 * (A * B) + 2 * (A * C) + 2 * (B * C) := by
      simp [Int.mul_add, Int.mul_comm]; omega
    have e2 : (2 * A + C) * (2 * B + C) =
        4 * (A * B) + 2 * (A * C) + 2 * (B * C) + C * C := by
      simp [Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
    have e3 : (A - B) * (A - B) = A * A - 2 * (A * B) + B * B := by
      simp [Int.mul_sub, Int.mul_comm]; omega
    omega
  have hu : 2 * u * u = 2 * (u * u) := Int.mul_assoc 2 u u
  have hv : 2 * v * v = 2 * (v * v) := Int.mul_assoc 2 v v
  rw [hu, hv]
  exact hgen (u * u) (v * v) (2 * m * u * v)

/-- 5. Nonnegativity corollary of Theorem 4 over Int. -/
theorem torus_boundary_geom_mean_le (u v m : Int) :
    (2 * u * u + 2 * m * u * v) * (2 * v * v + 2 * m * u * v) ≤
    (u * u + v * v + 2 * m * u * v) * (u * u + v * v + 2 * m * u * v) := by
  have h := torus_boundary_geom_mean_identity u v m
  have hsq : 0 ≤ (u * u - v * v) * (u * u - v * v) := int_sq_nonneg (u * u - v * v)
  omega

/-- 6. Exact transverse-vs-longitudinal Combes-Thomas factorization over Int. -/
theorem ym_tr_lo_factorization (c d : Int) :
    (4 * c * c + 4 * c + 8 * d - 16) - (4 * (d - 1) * c + 4 * (d - 1)) =
    4 * (c - 1) * (c - (d - 3)) := by
  have e1 : 4 * (d - 1) * c + 4 * (d - 1) = 4 * (d * c) - 4 * c + 4 * d - 4 := by
    simp [Int.sub_mul, Int.mul_sub, Int.mul_assoc]; omega
  have e2 : 4 * (c - 1) * (c - (d - 3)) = 4 * (c * c) - 4 * (d * c) + 8 * c + 4 * d - 12 := by
    simp [Int.sub_mul, Int.mul_sub, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
  have e3 : 4 * c * c = 4 * (c * c) := Int.mul_assoc 4 c c
  omega

/-- 7. Transverse dominance for d <= 4 and c >= 1 over Int. -/
theorem ym_tr_dominates_d_le_4 (c d : Int) (hc : 1 ≤ c) (hd : d ≤ 4) :
    4 * (d - 1) * c + 4 * (d - 1) ≤ 4 * c * c + 4 * c + 8 * d - 16 := by
  have hf := ym_tr_lo_factorization c d
  have h1 : 0 ≤ c - 1 := by omega
  have h2 : 0 ≤ c - (d - 3) := by omega
  have hp : 0 ≤ (c - 1) * (c - (d - 3)) := Int.mul_nonneg h1 h2
  have h4p : 0 ≤ 4 * ((c - 1) * (c - (d - 3))) := Int.mul_nonneg (by omega) hp
  have hassoc : 4 * (c - 1) * (c - (d - 3)) = 4 * ((c - 1) * (c - (d - 3))) :=
    Int.mul_assoc 4 (c - 1) (c - (d - 3))
  omega

/-- 8. At mu = 0 (c = 1), both coefficients equal 8(d - 1). -/
theorem ym_mu0_recovers_szz (d : Int) :
    4 * 1 * 1 + 4 * 1 + 8 * d - 16 = 8 * (d - 1) ∧
    4 * (d - 1) * 1 + 4 * (d - 1) = 8 * (d - 1) := by
  exact ⟨by omega, by omega⟩

/-- 9. Exact SU(N) Schwinger-Dyson trace-spread algebraic cancellation. -/
theorem su_sd_spread_cancel (N : Int) :
    2 * (N - 1) * (N + 1) = 2 * (N * N - 1) := by
  have e : (N - 1) * (N + 1) = N * N - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  rw [Int.mul_assoc, e]

/-- 10. Cleared-denominator master ratio function Phi(p/q, a/b) = 1 - (p/(4q))*(a/b)^2 - a^2/(2b(2b-a)).
        Numerator after clearing positive denominator 4 * q * b^2 * (2b - a): -/
def masterRatioNum (p q a b : Int) : Int :=
  4 * q * (b * b) * (2 * b - a) - p * (a * a) * (2 * b - a) - 2 * q * (a * a) * b

/-- 11. Exact monotonicity of masterRatioNum in Lambda = p/q:
        If p1/q1 <= p2/q2 (cleared: p1*q2 <= p2*q1) and 0 < 2b - a, then
        masterRatioNum(p2, q2, a, b) * q1 <= masterRatioNum(p1, q1, a, b) * q2. -/
theorem masterRatio_mono_in_lambda (p1 q1 p2 q2 a b : Int)
    (hle : p1 * q2 ≤ p2 * q1) (h2ba : 0 ≤ 2 * b - a) :
    masterRatioNum p2 q2 a b * q1 ≤ masterRatioNum p1 q1 a b * q2 := by
  unfold masterRatioNum
  have hdiff :
      (4 * q1 * (b * b) * (2 * b - a) - p1 * (a * a) * (2 * b - a) - 2 * q1 * (a * a) * b) * q2 -
      (4 * q2 * (b * b) * (2 * b - a) - p2 * (a * a) * (2 * b - a) - 2 * q2 * (a * a) * b) * q1 =
      (p2 * q1 - p1 * q2) * ((a * a) * (2 * b - a)) := by
    simp [Int.sub_mul, Int.mul_sub, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]; omega
  have h1 : 0 ≤ p2 * q1 - p1 * q2 := by omega
  have h2 : 0 ≤ a * a := int_sq_nonneg a
  have h3 : 0 ≤ (a * a) * (2 * b - a) := Int.mul_nonneg h2 h2ba
  have hp : 0 ≤ (p2 * q1 - p1 * q2) * ((a * a) * (2 * b - a)) := Int.mul_nonneg h1 h3
  omega

/-- 12. Universal all-N SU(N)/U(N) expansion ratio > 1.1099x CNS25 directly from masterRatioNum
        and Lambda_{SU(N)} = N/(N+1) < 1 for ALL N >= 2. -/
theorem su_masterRatio_all_N (N : Int) (hN : 2 ≤ N) :
    0 < masterRatioNum N (N + 1) 11099 10000 := by
  have hbase : 0 < masterRatioNum 1 1 11099 10000 := by decide
  have hmono := masterRatio_mono_in_lambda N (N + 1) 1 1 11099 10000 (by omega) (by omega)
  have hpos : 0 < masterRatioNum 1 1 11099 10000 * (N + 1) :=
    Int.mul_pos hbase (by omega)
  omega

/-- 13. Universal all-N SO(2N) expansion ratio > 1.1715x CNS25 directly from masterRatioNum
        and Lambda_{SO(2N)} = (N-1)/(2N-1) < 1/2 for ALL N >= 2. -/
theorem so_masterRatio_all_N (N : Int) (hN : 2 ≤ N) :
    0 < masterRatioNum (N - 1) (2 * N - 1) 11715 10000 := by
  have hbase : 0 < masterRatioNum 1 2 11715 10000 := by decide
  have hmono := masterRatio_mono_in_lambda (N - 1) (2 * N - 1) 1 2 11715 10000 (by omega) (by omega)
  have hpos : 0 < masterRatioNum 1 2 11715 10000 * (2 * N - 1) :=
    Int.mul_pos hbase (by omega)
  omega

/-- 14. Universal all-N Sp(N) expansion ratio > 1.1506x direct BE directly from masterRatioNum
        and Lambda_{Sp(N)} = (N+1)/(2N+1) <= 2/3 for ALL N >= 1. -/
theorem sp_masterRatio_all_N (N : Int) (hN : 1 ≤ N) :
    0 < masterRatioNum (N + 1) (2 * N + 1) 11506 10000 := by
  have hbase : 0 < masterRatioNum 2 3 11506 10000 := by decide
  have hmono := masterRatio_mono_in_lambda (N + 1) (2 * N + 1) 2 3 11506 10000 (by omega) (by omega)
  have hpos : 0 < masterRatioNum 2 3 11506 10000 * (2 * N + 1) :=
    Int.mul_pos hbase (by omega)
  omega

/-- 15. Universal boundary string-tension formula at beta_CNS = 1/(8(d-1)):
        cosh(2 mu) < (d + 1)/2 for all d >= 2. -/
theorem su_boundary_cosh2mu_all_d (d : Nat) (hd : 2 ≤ d) :
    3 * (d - 1) - 2 * (d - 2) = d + 1 ∧ 2 < d + 1 := by
  exact ⟨by omega, by omega⟩

/-- 16. Cleared-denominator universal SU(N)/U(N) cubic P(a) = 8a^3 - 8a^2 - 2a + 1. -/
def cubicSU (num den : Int) : Int :=
  8 * num * num * num - 8 * num * num * den - 2 * num * den * den + den * den * den

theorem su_universal_cubic_cert :
    cubicSU 1 4 = 8 ∧
    0 < cubicSU 11 40 ∧
    0 < cubicSU 277478 1000000 ∧
    cubicSU 277480 1000000 < 0 := by
  decide

/-- 17. Exact closed-form factorization and root enclosure of asymptotic SO(2N)/Sp(N) cubic
        Q(a) = 32a^3 - 24a^2 - 4a + 1 = (4a + 1)(8a^2 - 8a + 1). -/
def cubicSOSpInf (num den : Int) : Int :=
  32 * num * num * num - 24 * num * num * den - 4 * num * den * den + den * den * den

theorem so_sp_asymptotic_cubic_factor (a d : Int) :
    cubicSOSpInf a d = (4 * a + d) * (8 * a * a - 8 * a * d + d * d) := by
  unfold cubicSOSpInf
  have h1 : (4 * a + d) * (8 * a * a - 8 * a * d + d * d) =
      32 * (a * (a * a)) - 24 * (a * (a * d)) - 4 * (a * (d * d)) + d * (d * d) := by
    have e : (4 * a + d) * (8 * a * a - 8 * a * d + d * d) =
        (4 * a) * (8 * a * a) - (4 * a) * (8 * a * d) + (4 * a) * (d * d) +
        d * (8 * a * a) - d * (8 * a * d) + d * (d * d) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]; omega
    have h32x : ∀ x : Int, 4 * (8 * x) = 32 * x := fun x => by omega
    have t1 : (4 * a) * (8 * a * a) = 32 * (a * (a * a)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, h32x]
    have t2 : (4 * a) * (8 * a * d) = 32 * (a * (a * d)) := by
      simp [Int.mul_assoc, Int.mul_left_comm, h32x]
    have t3 : (4 * a) * (d * d) = 4 * (a * (d * d)) := by
      simp [Int.mul_assoc]
    have t4 : d * (8 * a * a) = 8 * (a * (a * d)) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    have t5 : d * (8 * a * d) = 8 * (a * (d * d)) := by
      simp [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    omega
  have l1 : 32 * a * a * a = 32 * (a * (a * a)) := by simp [Int.mul_assoc]
  have l2 : 24 * a * a * d = 24 * (a * (a * d)) := by simp [Int.mul_assoc]
  have l3 : 4 * a * d * d = 4 * (a * (d * d)) := by simp [Int.mul_assoc]
  have l4 : d * d * d = d * (d * d) := by simp [Int.mul_assoc]
  omega

theorem so_sp_asymptotic_cubic_cert :
    0 < cubicSOSpInf 1 8 ∧
    0 < cubicSOSpInf 14644 100000 ∧
    cubicSOSpInf 14645 100000 < 0 := by
  decide

/-- 18. Exact derivation and proof of the 4D string-tension crossover at beta = 1/25:
        3 * ((13/50) * (481/1250)) / (36/625) - 2 = 3853/1200 > 17/8 = 2*(5/4)^2 - 1. -/
theorem crossover_4d_at_beta_1_25 :
    3 * (13 * 481 * 625) - 2 * (50 * 1250 * 36) = 3853 * 1875 ∧
    50 * 1250 * 36 = 1200 * 1875 ∧
    17 * 1200 < 3853 * 8 := by
  decide

/-- 19. Exact negative sign of every numerator term in the monotone-ratio derivative:
        For all m < n in Nat, (m - n) * ((n + 2) - (m + 2)) < 0 over Int
        (the exact numerator of (m - n) * (1/(m + 2) - 1/(n + 2)) < 0). -/
theorem monotone_ratio_term_neg (m n : Nat) (h : m < n) :
    ((m : Int) - (n : Int)) * (((n : Int) + 2) - ((m : Int) + 2)) < 0 := by
  have h1 : ((m : Int) - (n : Int)) < 0 := by omega
  have h2 : 0 < ((n : Int) + 2) - ((m : Int) + 2) := by omega
  have hneg : 0 < -((m : Int) - (n : Int)) := by omega
  have hp : 0 < (-((m : Int) - (n : Int))) * (((n : Int) + 2) - ((m : Int) + 2)) :=
    Int.mul_pos hneg h2
  have heq : (-((m : Int) - (n : Int))) * (((n : Int) + 2) - ((m : Int) + 2)) =
      -(((m : Int) - (n : Int)) * (((n : Int) + 2) - ((m : Int) + 2))) :=
    Int.neg_mul ((m : Int) - (n : Int)) (((n : Int) + 2) - ((m : Int) + 2))
  omega

/-- 20. Exact Bessel I_2(2) tail ratio lower bound for all m >= 4:
        the consecutive term ratio 1 / ((m + 1) * (m + 3)) is <= 1 / 35,
        justifying the exact geometric-series tail factor 35 / 34. -/
theorem bessel_i2_tail_ratio_ge_35 (m : Nat) (hm : 4 ≤ m) :
    35 ≤ (m + 1) * (m + 3) := by
  have h1 : 5 ≤ m + 1 := by omega
  have h2 : 7 ≤ m + 3 := by omega
  have hmul : 5 * 7 ≤ (m + 1) * (m + 3) := Nat.mul_le_mul h1 h2
  omega

/-- 21. Cleared-denominator truncated-series arithmetic check at kappa = 2:
        2 * (1/2 + 1/6 + 1/48 + 1/720 + (1/17280) * (35/34)) < 1 + 1/2 + 1/12 + 1/144,
        cleared over common denominator 17280 * 34 = 587520. -/
theorem su2_bessel_u2_lt_half_arith :
    let den : Nat := 17280 * 34
    let i1_lo_num : Nat := (17280 + 8640 + 1440 + 120) * 34
    let i2_hi_num : Nat := (8640 + 2880 + 360 + 24) * 34 + 35
    2 * i2_hi_num < i1_lo_num ∧ den = 587520 := by
  decide

end M4Paper29
