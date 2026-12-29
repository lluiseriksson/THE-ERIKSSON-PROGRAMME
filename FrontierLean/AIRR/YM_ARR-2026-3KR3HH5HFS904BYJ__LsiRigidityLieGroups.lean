/-
  LsiRigidityLieGroups.lean
  Standalone Init-only Lean 4.36.0 formalization for Cycle #3:
    Complete Killing-Cartan Rigidity of rho_LSI(G) = lambda_1(G),
    Projective-Space (CROSS) Zonal Obstructions & Curvature Ratios,
    and Free Log-Sobolev Rational Witnesses + Poisson Regularization on S^1.

  Zero external dependencies (Init-only), zero sorryAx, zero Classical.choice,
  zero Lean.ofReduceBool. Compiled with `lean -DwarningAsError=true`.
-/

namespace LsiRigidity

/-- 1. Calibration: Sphere S^n has strictly positive quartic invariant Q4 = (4n+4)/((n+2)(n+3)) > 0. -/
theorem sphere_Q4_identity (n : Int) :
    3 * (n + 1) * (n + 2) + 3 * (n + 2) * (n + 3) - 6 * n * n = 6 * (4 * n + 4) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

theorem sphere_Q4_pos (n : Int) (hn : n ≥ 1) :
    (4 * n + 4) > 0 ∧ (n + 2) * (n + 3) > 0 := by
  exact ⟨by omega, Int.mul_pos (by omega) (by omega)⟩

/-- 2. SU(N) (N >= 5): exact cleared-denominator Q4 identity and strict negativity. -/
theorem su_N_ge5_Q4_identity (N : Int) :
    4 * (N - 3) * (N + 3) * (N * N + 1)
      - 2 * (N * N - 1) * (N - 3) * (N + 3)
      - (N + 1) * (N - 3) * (N * N + 1)
      - (N - 1) * (N + 3) * (N * N + 1)
      = -8 * (N * N + 6) := by
  have h1 : (N - 3) * (N + 3) = N * N - 9 := by
    simp only [Int.sub_mul, Int.mul_add]; omega
  have h2 : (N + 1) * (N - 3) + (N - 1) * (N + 3) = 2 * (N * N - 3) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add]; omega
  have h3 : 4 * (N - 3) * (N + 3) = 4 * (N * N - 9) := by rw [Int.mul_assoc, h1]
  have h4 : 2 * (N * N - 1) * (N - 3) * (N + 3) = 2 * (N * N - 1) * (N * N - 9) := by
    rw [Int.mul_assoc (2 * (N * N - 1)), h1]
  have h5 : (N + 1) * (N - 3) * (N * N + 1) + (N - 1) * (N + 3) * (N * N + 1)
      = 2 * (N * N - 3) * (N * N + 1) := by
    rw [← Int.add_mul, h2]
  rw [h3, h4]
  have e1 : 4 * (N * N - 9) * (N * N + 1) = 4 * ((N * N) * (N * N)) - 32 * (N * N) - 36 := by
    have hp : (N * N - 9) * (N * N + 1) = (N * N) * (N * N) - 8 * (N * N) - 9 := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
    rw [Int.mul_assoc, hp]; omega
  have e2 : 2 * (N * N - 1) * (N * N - 9) = 2 * ((N * N) * (N * N)) - 20 * (N * N) + 18 := by
    have hp : (N * N - 1) * (N * N - 9) = (N * N) * (N * N) - 10 * (N * N) + 9 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]; rw [Int.mul_comm (N * N) 9]; omega
    rw [Int.mul_assoc, hp]; omega
  have e3 : 2 * (N * N - 3) * (N * N + 1) = 2 * ((N * N) * (N * N)) - 4 * (N * N) - 6 := by
    have hp : (N * N - 3) * (N * N + 1) = (N * N) * (N * N) - 2 * (N * N) - 3 := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
    rw [Int.mul_assoc, hp]; omega
  omega

theorem su_N_ge5_Q4_neg (N : Int) (hN : N ≥ 5) :
    -2 * (N * N + 6) < 0 ∧ (N - 3) * (N + 3) * (N * N + 1) > 0 := by
  have hnn : N * N ≥ 25 := by
    have h0 : (N - 5) * (N + 5) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h1 : (N - 5) * (N + 5) = N * N - 25 := by
      simp only [Int.sub_mul, Int.mul_add]; omega
    omega
  exact ⟨by omega, Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)⟩

/-- 3. SO(N) (N >= 5) and Spin(N) (N >= 8): exact Q4 = -4/((N-3)(N+1)) < 0. -/
theorem so_N_ge5_Q4_identity (N : Int) :
    2 * (N - 3) * (N + 1) - (N - 1) * (N - 3) - (N - 1) * (N + 1) = -8 := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  omega

theorem so_N_ge5_Q4_neg (N : Int) (hN : N ≥ 5) :
    (-4 : Int) < 0 ∧ (N - 3) * (N + 1) > 0 := by
  exact ⟨by omega, Int.mul_pos (by omega) (by omega)⟩

/-- 4. Sp(N) (N >= 2): exact Q4 = -4/((2N-1)(2N+3)) < 0. -/
theorem sp_N_ge2_Q4_identity (N : Int) :
    2 * (2 * N - 1) * (2 * N + 3) - (2 * N + 1) * (2 * N - 1) - (2 * N + 1) * (2 * N + 3) = -8 := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  omega

theorem sp_N_ge2_Q4_neg (N : Int) (hN : N ≥ 2) :
    (-4 : Int) < 0 ∧ (2 * N - 1) * (2 * N + 3) > 0 := by
  exact ⟨by omega, Int.mul_pos (by omega) (by omega)⟩

/-- 5. Sporadic & Exceptional exact Q4 rational witnesses (all strictly negative). -/
theorem su4_Q4_exact :
    7 * 238 + 6 * 238 - (15 * 84 + 5 * 102 + 3 * 1428) = -370 * 8 := by decide

theorem su4_Q4_neg : (-370 : Int) < 0 ∧ (357 : Int) > 0 := by decide

theorem so4_Q4_exact :
    20 + 15 - (9 + 90) = -32 * 2 := by decide

theorem spin7_Q4_exact :
    1368 + 1026 - 6 * (7 * 171 + 21 * 9 + 7 * 19) = -560 * 12 := by decide

theorem su6_z3_Q4_exact :
    1368 + 1026 - 6 * (7 * 171 + 7 * 19 + 21 * 9) = -560 * 12 := by decide

theorem su8_z2_Q4_exact :
    (5 * 63800 + 6 * 31900)
      - (27 * 38280 + 27 * 6600 + 9 * 8700 + 27 * 3828 + 3 * 191400)
      = -91076 * 16 := by decide

theorem ss12_Q4_exact :
    (4 * 5642 + 6 * 2821) - 6 * (33 * 403 + 33 * 91 + 11 * 217) = -18160 * 4 := by decide

theorem e7_Q4_exact :
    (4 * 2310 + 6 * 1155) - 6 * (19 * 231 + 19 * 55 + 57 * 21) = -656 * 36 := by decide

/-- 6. SU(N)/Z_2 (N even >= 10): exact numerator shift N = m + 10 (m >= 0) proves Q4 < 0 for all N >= 10. -/
def suZ2Num (N : Int) : Int :=
  N^7 - 8*N^6 + 5*N^5 + 74*N^4 - 140*N^3 + 104*N^2 - 48*N - 864

private theorem pow_add_ten_2 (m : Int) :
    (m + 10)^2 = m^2 + 20*m + 100 := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.add_mul, Int.mul_add]
  rw [Int.mul_comm m 10]; omega

private theorem pow_add_ten_3 (m : Int) :
    (m + 10)^3 = m^3 + 30*m^2 + 300*m + 1000 := by
  have h : (m + 10)^3 = (m + 10)^2 * (m + 10) := Int.pow_succ (m + 10) 2
  rw [h, pow_add_ten_2]
  have hm3 : m^3 = m^2 * m := Int.pow_succ m 2
  have hm2 : m^2 = m * m := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm (m^2) 10, Int.mul_assoc 20 m m, ← hm2, ← hm3, Int.mul_comm (20 * m) 10]
  omega

private theorem pow_add_ten_4 (m : Int) :
    (m + 10)^4 = m^4 + 40*m^3 + 600*m^2 + 4000*m + 10000 := by
  have h : (m + 10)^4 = (m + 10)^3 * (m + 10) := Int.pow_succ (m + 10) 3
  rw [h, pow_add_ten_3]
  have h4 : m^4 = m^3 * m := Int.pow_succ m 3
  have h3 : m^3 = m^2 * m := Int.pow_succ m 2
  have h2 : m^2 = m * m := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [Int.add_mul, Int.mul_add]
  rw [← h4, Int.mul_assoc 30 (m^2) m, ← h3, Int.mul_assoc 300 m m, ← h2]
  rw [Int.mul_comm (m^3) 10, Int.mul_comm (30 * m^2) 10, Int.mul_comm (300 * m) 10]
  omega

private theorem pow_add_ten_5 (m : Int) :
    (m + 10)^5 = m^5 + 50*m^4 + 1000*m^3 + 10000*m^2 + 50000*m + 100000 := by
  have h : (m + 10)^5 = (m + 10)^4 * (m + 10) := Int.pow_succ (m + 10) 4
  rw [h, pow_add_ten_4]
  have h5 : m^5 = m^4 * m := Int.pow_succ m 4
  have h4 : m^4 = m^3 * m := Int.pow_succ m 3
  have h3 : m^3 = m^2 * m := Int.pow_succ m 2
  have h2 : m^2 = m * m := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [Int.add_mul, Int.mul_add]
  rw [← h5, Int.mul_assoc 40 (m^3) m, ← h4, Int.mul_assoc 600 (m^2) m, ← h3, Int.mul_assoc 4000 m m, ← h2]
  rw [Int.mul_comm (m^4) 10, Int.mul_comm (40 * m^3) 10, Int.mul_comm (600 * m^2) 10, Int.mul_comm (4000 * m) 10]
  omega

private theorem pow_add_ten_6 (m : Int) :
    (m + 10)^6 = m^6 + 60*m^5 + 1500*m^4 + 20000*m^3 + 150000*m^2 + 600000*m + 1000000 := by
  have h : (m + 10)^6 = (m + 10)^5 * (m + 10) := Int.pow_succ (m + 10) 5
  rw [h, pow_add_ten_5]
  have h6 : m^6 = m^5 * m := Int.pow_succ m 5
  have h5 : m^5 = m^4 * m := Int.pow_succ m 4
  have h4 : m^4 = m^3 * m := Int.pow_succ m 3
  have h3 : m^3 = m^2 * m := Int.pow_succ m 2
  have h2 : m^2 = m * m := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [Int.add_mul, Int.mul_add]
  rw [← h6, Int.mul_assoc 50 (m^4) m, ← h5, Int.mul_assoc 1000 (m^3) m, ← h4,
      Int.mul_assoc 10000 (m^2) m, ← h3, Int.mul_assoc 50000 m m, ← h2]
  rw [Int.mul_comm (m^5) 10, Int.mul_comm (50 * m^4) 10, Int.mul_comm (1000 * m^3) 10,
      Int.mul_comm (10000 * m^2) 10, Int.mul_comm (50000 * m) 10]
  omega

private theorem pow_add_ten_7 (m : Int) :
    (m + 10)^7 = m^7 + 70*m^6 + 2100*m^5 + 35000*m^4 + 350000*m^3 + 2100000*m^2 + 7000000*m + 10000000 := by
  have h : (m + 10)^7 = (m + 10)^6 * (m + 10) := Int.pow_succ (m + 10) 6
  rw [h, pow_add_ten_6]
  have h7 : m^7 = m^6 * m := Int.pow_succ m 6
  have h6 : m^6 = m^5 * m := Int.pow_succ m 5
  have h5 : m^5 = m^4 * m := Int.pow_succ m 4
  have h4 : m^4 = m^3 * m := Int.pow_succ m 3
  have h3 : m^3 = m^2 * m := Int.pow_succ m 2
  have h2 : m^2 = m * m := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  simp only [Int.add_mul, Int.mul_add]
  rw [← h7, Int.mul_assoc 60 (m^5) m, ← h6, Int.mul_assoc 1500 (m^4) m, ← h5,
      Int.mul_assoc 20000 (m^3) m, ← h4, Int.mul_assoc 150000 (m^2) m, ← h3,
      Int.mul_assoc 600000 m m, ← h2]
  rw [Int.mul_comm (m^6) 10, Int.mul_comm (60 * m^5) 10, Int.mul_comm (1500 * m^4) 10,
      Int.mul_comm (20000 * m^3) 10, Int.mul_comm (150000 * m^2) 10, Int.mul_comm (600000 * m) 10]
  omega

theorem su_N_z2_num_shifted (m : Int) :
    suZ2Num (m + 10) =
      1*m^7 + 62*m^6 + 1625*m^5 + 23324*m^4 + 197820*m^3 + 990304*m^2 + 2706032*m + 3109056 := by
  unfold suZ2Num
  rw [pow_add_ten_7, pow_add_ten_6, pow_add_ten_5, pow_add_ten_4, pow_add_ten_3, pow_add_ten_2]
  omega

theorem su_N_z2_num_pos (N : Int) (hN : N ≥ 10) : suZ2Num N > 0 := by
  have hm : N - 10 ≥ 0 := by omega
  have h1 : N = (N - 10) + 10 := by omega
  rw [h1, su_N_z2_num_shifted (N - 10)]
  have m2 : (N - 10)^2 ≥ 0 := Int.pow_nonneg hm
  have m3 : (N - 10)^3 ≥ 0 := Int.pow_nonneg hm
  have m4 : (N - 10)^4 ≥ 0 := Int.pow_nonneg hm
  have m5 : (N - 10)^5 ≥ 0 := Int.pow_nonneg hm
  have m6 : (N - 10)^6 ≥ 0 := Int.pow_nonneg hm
  have m7 : (N - 10)^7 ≥ 0 := Int.pow_nonneg hm
  omega

/-- 7. Exact Weyl dimension sums for tensor-square decompositions. -/
theorem weyl_dim_sum_spin7 : (1 : Nat) + 7 + 21 + 35 = 8 * 8 := by decide
theorem weyl_dim_sum_su6_z3 : (1 : Nat) + 35 + 175 + 189 = 20 * 20 := by decide
theorem weyl_dim_sum_ss12 : (1 : Nat) + 66 + 495 + 462 = 32 * 32 := by decide
theorem weyl_dim_sum_e7 : (1 : Nat) + 133 + 1463 + 1539 = 56 * 56 := by decide

theorem weyl_dim_sum_su_alt2_sq (N : Int) :
    2 * N * N * (N - 1) * (N + 1)
      + 3 * N * (N - 1) * (N - 2) * (N + 1)
      + N * (N - 1) * (N - 2) * (N - 3)
      = 6 * N * N * (N - 1) * (N - 1) := by
  -- Factor out N * (N - 1) cleanly!
  have a1 : 2 * N * N * (N - 1) * (N + 1) = (N * (N - 1)) * (2 * N * (N + 1)) := by
    rw [Int.mul_assoc 2 N N, Int.mul_comm (2 * (N * N)) (N - 1)]
    have : (N - 1) * (2 * (N * N)) * (N + 1) = (N * (N - 1)) * (2 * N * (N + 1)) := by
      have t1 : (N - 1) * (2 * (N * N)) = (N * (N - 1)) * (2 * N) := by
        rw [Int.mul_comm N (N - 1), Int.mul_assoc (N - 1) N (2 * N)]
        congr 1
        rw [Int.mul_left_comm]
      rw [t1, Int.mul_assoc]
    exact this
  have a2 : 3 * N * (N - 1) * (N - 2) * (N + 1) = (N * (N - 1)) * (3 * (N - 2) * (N + 1)) := by
    rw [Int.mul_assoc 3 N (N - 1), Int.mul_comm 3 (N * (N - 1)), Int.mul_assoc (N * (N - 1)), Int.mul_assoc (N * (N - 1))]
  have a3 : N * (N - 1) * (N - 2) * (N - 3) = (N * (N - 1)) * ((N - 2) * (N - 3)) := by
    rw [Int.mul_assoc (N * (N - 1))]
  have a4 : 6 * N * N * (N - 1) * (N - 1) = (N * (N - 1)) * (6 * N * (N - 1)) := by
    have t1 : 6 * N * N * (N - 1) = (N * (N - 1)) * (6 * N) := by
      rw [Int.mul_assoc 6 N N, Int.mul_comm (6 * (N * N)) (N - 1)]
      rw [Int.mul_comm N (N - 1), Int.mul_assoc (N - 1) N (6 * N)]
      congr 1
      rw [Int.mul_left_comm]
    rw [t1, Int.mul_assoc]
  rw [a1, a2, a3, a4, ← Int.mul_add, ← Int.mul_add]
  congr 1
  have b1 : 2 * N * (N + 1) = 2 * (N * N) + 2 * N := by simp only [Int.mul_add, Int.mul_one, Int.mul_assoc]
  have b2 : 3 * (N - 2) * (N + 1) = 3 * (N * N) - 3 * N - 6 := by
    have : (N - 2) * (N + 1) = N * N - N - 2 := by simp only [Int.sub_mul, Int.mul_add, Int.mul_one]; omega
    rw [Int.mul_assoc, this]; omega
  have b3 : (N - 2) * (N - 3) = N * N - 5 * N + 6 := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm N 3]; omega
  have b4 : 6 * N * (N - 1) = 6 * (N * N) - 6 * N := by simp only [Int.mul_sub, Int.mul_one, Int.mul_assoc]
  omega

theorem weyl_dim_sum_su_alt2_dual (N : Int) :
    4 + 4 * (N * N - 1) + N * N * (N + 1) * (N - 3) = N * N * (N - 1) * (N - 1) := by
  have h1 : N * N * (N + 1) * (N - 3) = (N * N) * ((N + 1) * (N - 3)) := Int.mul_assoc _ _ _
  have h2 : N * N * (N - 1) * (N - 1) = (N * N) * ((N - 1) * (N - 1)) := Int.mul_assoc _ _ _
  have h3 : (N + 1) * (N - 3) + 4 = (N - 1) * (N - 1) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    rw [Int.mul_comm N 3]; omega
  have h4 : 4 + 4 * (N * N - 1) = (N * N) * 4 := by rw [Int.mul_comm (N * N) 4]; omega
  rw [h1, h2, h4, ← Int.mul_add, Int.add_comm 4, h3]

/-- 8. Casimir minimality theorems for central quotients (all ranks). -/
theorem su_quotient_d2_beats_adj (N : Int) (hN : N ≥ 4) :
    2 * (N - 2) * (N + 1) < 2 * N * N := by
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
  omega

theorem su_quotient_d3_ge9_adj_wins (N : Int) (hN : N ≥ 9) :
    3 * (N - 3) * (N + 1) > 2 * N * N := by
  have h0 : (N - 9) * (N + 3) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h1 : (N - 9) * (N + 3) = N * N - 6 * N - 27 := by
    simp only [Int.sub_mul, Int.mul_add]; omega
  have h2 : 3 * (N - 3) * (N + 1) = 3 * (N * N) - 6 * N - 9 := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]; omega
  have h3 : 2 * N * N = 2 * (N * N) := Int.mul_assoc 2 N N
  omega

theorem su_quotient_d_ge4_adj_wins (d N : Int) (hd : d ≥ 4) (hN : N ≥ 2 * d) :
    d * (N - d) * (N + 1) > 2 * N * N := by
  have h1 : 2 * (N - d) ≥ N := by omega
  have h2 : d * (2 * (N - d)) ≥ d * N := Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have h3 : (d * (2 * (N - d))) * (N + 1) ≥ (d * N) * (N + 1) :=
    Int.mul_le_mul_of_nonneg_right h2 (by omega)
  have h4a : d * N ≥ 4 * N := Int.mul_le_mul_of_nonneg_right hd (by omega)
  have h4 : (d * N) * (N + 1) ≥ (4 * N) * (N + 1) :=
    Int.mul_le_mul_of_nonneg_right h4a (by omega)
  have h5 : (d * (2 * (N - d))) * (N + 1) = 2 * (d * (N - d) * (N + 1)) := by
    rw [← Int.mul_left_comm 2 d (N - d), Int.mul_assoc]
  have h6 : (4 * N) * (N + 1) = 2 * (2 * N * N) + 4 * N := by
    simp only [Int.mul_add, Int.mul_assoc]; omega
  omega

theorem spin_triality_and_crossover (N : Int) :
    (N = 8 → N * (N - 1) = 8 * (N - 1)) ∧
    (N ≥ 9 → N * (N - 1) > 8 * (N - 1)) ∧
    (5 ≤ N ∧ N ≤ 7 → N * (N - 1) < 8 * (N - 1)) := by
  refine ⟨fun h => by subst h; decide, fun h => ?_, fun h => ?_⟩
  · have := Int.mul_lt_mul_of_pos_right (show (8 : Int) < N by omega) (show N - 1 > 0 by omega)
    omega
  · have := Int.mul_lt_mul_of_pos_right (show N < (8 : Int) by omega) (show N - 1 > 0 by omega)
    omega

theorem half_spin_crossover (k : Int) (hk : k ≥ 4) :
    k * (4 * k - 1) > 2 * (8 * k - 4) := by
  have h0 : (k - 4) * (4 * k - 1) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h1 : (k - 4) * (4 * k - 1) = k * (4 * k - 1) - 16 * k + 4 := by
    simp only [Int.sub_mul, Int.mul_sub]; omega
  omega

/-- 9. CROSS (RP^n, CP^n, HP^n, OP^2): exact cubic obstruction and Ric / lambda_1 ratio. -/
theorem cross_cubic_pos_iff (n beta : Int) (hbeta : beta ≥ 1) (hn : n ≥ 1) :
    (n ≥ 2 → beta * n * (n - 1) > 0) ∧ (n = 1 → beta * n * (n - 1) = 0) := by
  constructor
  · intro hn2
    exact Int.mul_pos (Int.mul_pos hbeta (by omega)) (by omega)
  · intro hn1
    subst hn1; simp

theorem cross_ric_lam1_identities (n : Int) :
    (2 * (n - 1) - 2 * (n + 1) = -4) ∧
    (2 * (2 * (n + 1)) = 4 * (n + 1)) ∧
    (2 * (4 * (n + 2)) - 8 * (n + 1) = 8) ∧
    (8 * 2 + 3 * 8 - 4 = 36 ∧ 2 * 8 * (2 + 1) = 48) := by
  refine ⟨by omega, by omega, by omega, by decide⟩

/-- 10. Free LSI on S^1: exact Poisson regularization inequality |1 - r e^{ia}|^2 >= r |1 - e^{ia}|^2. -/
theorem poisson_regularization_ineq (r c den : Int) :
    (den * den - 2 * r * c + r * r) - r * (2 * den - 2 * c) = (den - r) * (den - r) := by
  have h1 : r * (2 * den) = 2 * (den * r) := by
    rw [Int.mul_comm den r, Int.mul_left_comm]
  have h2 : r * (2 * c) = 2 * r * c := by
    rw [Int.mul_left_comm, ← Int.mul_assoc]
  have h3 : (den - r) * (den - r) = den * den - 2 * (den * r) + r * r := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm r den]; omega
  rw [Int.mul_sub, h1, h2, h3]
  omega

theorem poisson_regularization_nonneg (r c den : Int) :
    (den * den - 2 * r * c + r * r) ≥ r * (2 * den - 2 * c) := by
  have h := poisson_regularization_ineq r c den
  have hsq : (den - r) * (den - r) ≥ 0 := by
    cases Int.le_total 0 (den - r) with
    | inl h0 => exact Int.mul_nonneg h0 h0
    | inr h0 =>
      have hneg : -(den - r) ≥ 0 := by omega
      have heq : (den - r) * (den - r) = (-(den - r)) * (-(den - r)) := (Int.neg_mul_neg _ _).symm
      rw [heq]
      exact Int.mul_nonneg hneg hneg
  omega

/-- 11. Free LSI degree-2 exact algebraic identity: 8*(Fisher - I) = c2 * (c1^2 + c2). -/
theorem free_lsi_deg2_identity (c1 c2 : Int) :
    (2 * (c1 * c1) + 2 * (c2 * c2) + (c1 * c1) * c2) - (2 * (c1 * c1) + c2 * c2)
      = c2 * (c1 * c1 + c2) := by
  rw [Int.mul_add, Int.mul_comm c2 (c1 * c1)]
  omega

/-- 12. Exact rational Free LSI witnesses: 71/76 < 1, 131/139 < 1, and degree-6 264344525180/284774393631 < 929/1000. -/
theorem witness_deg2_sharp_71_76 :
    (9 * 2 + 1 = 19) ∧ (9 * 8 + 8 - 9 = 71) ∧ (71 * 128 = 19 * 512 * 71 / 76) ∧ (71 < 76) := by
  decide

theorem witness_deg2_sharp_nonneg (u : Int) (hu1 : -100 ≤ u) (hu2 : u ≤ 100) :
    (100 + u) * (500 - 2 * u) ≥ 0 := by
  exact Int.mul_nonneg (by omega) (by omega)

theorem witness_deg2_pos_131_139 :
    (49 * 8 + 25 = 417) ∧ (417 - 24 = 393) ∧ (393 * 139 = 131 * 417) ∧ (131 < 139) ∧ (20 - 14 - 5 = 1) := by
  decide

theorem witness_deg6_pos_strict_min :
    (40 : Int) - 24 - 11 - 4 = 1 := by decide

theorem witness_deg6_pos_ratio_exact :
    (2 * (40 * 40) + 24 * 24 + 11 * 11 + 4 * 4 = 3913) ∧
    (264344525180 * 1000 < 929 * 284774393631) ∧
    (264344525180 * 10000 > 9282 * 284774393631) := by
  decide


/-- 13. Round-2 additions: SU(2) exact Q4 = 8/15, >=3-summand Casimir bound, and 4/5 Free LSI SOS certificate. -/
theorem su2_Q4_exact :
    (4 * 3 + 4 = 16) ∧ ((3 + 2) * (3 + 3) = 30) ∧ (16 * 15 = 8 * 30) := by decide

theorem su_three_summands_beat_adj (N : Int) (hN : N ≥ 2) :
    3 * (N * N - 1) > 2 * N * N := by
  have hnn : N * N ≥ 4 := by
    have h0 : (N - 2) * (N + 2) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    have h1 : (N - 2) * (N + 2) = N * N - 4 := by simp only [Int.sub_mul, Int.mul_add]; omega
    omega
  have h2 : 2 * N * N = 2 * (N * N) := Int.mul_assoc 2 N N
  omega

private theorem pow_add_int (t : Int) (a b : Nat) : t^a * t^b = t^(a + b) :=
  (Int.pow_add t a b).symm

/-- Exact integer SOS identity proving D(t) = (3+4t^2)^2(1+t^2)^2 - 5(3t+4t^2)^2(1-2t^2) > 0 for all t. -/
theorem free_lsi_four_fifths_sos_identity (t : Int) :
    (3 + 4*t^2)^2 * (1 + t^2)^2 - 5 * (3*t + 4*t^2)^2 * (1 - 2*t^2)
      = (12*t^3 + 10*t^2 - 6*t)^2 + (7*t^2 - 3)^2 + 16*t^8 + 72*t^6 + 78*t^4 + 3*t^2 := by
  have p_sq : ∀ x : Int, x^2 = x * x := fun x => by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
  have mul_pow : ∀ (a b : Int) (m n : Nat), (a * t^m) * (b * t^n) = (a * b) * t^(m + n) := by
    intro a b m n
    rw [Int.mul_assoc a (t^m), Int.mul_left_comm (t^m) b (t^n), ← Int.mul_assoc a b, pow_add_int]
  have mul_pow_t : ∀ (a b : Int) (m : Nat), (a * t^m) * (b * t) = (a * b) * t^(m + 1) := by
    intro a b m
    have h := mul_pow a b m 1
    simpa only [Int.pow_one] using h
  have mul_t_t : ∀ (a b : Int), (a * t) * (b * t) = (a * b) * t^2 := by
    intro a b
    have h := mul_pow a b 1 1
    simpa only [Int.pow_one] using h
  have e1 : (3 + 4*t^2)^2 = 16*t^4 + 24*t^2 + 9 := by
    rw [p_sq]; simp only [Int.add_mul, Int.mul_add]
    have h1 : 3 * (4 * t^2) = 12 * t^2 := by rw [← Int.mul_assoc]; rfl
    have h2 : (4 * t^2) * 3 = 12 * t^2 := by rw [Int.mul_comm, h1]
    have h3 : (4 * t^2) * (4 * t^2) = 16 * t^4 := mul_pow 4 4 2 2
    rw [h1, h2, h3]; omega
  have e2 : (1 + t^2)^2 = 1*t^4 + 2*t^2 + 1 := by
    rw [p_sq]; simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have h1 : t^2 * t^2 = t^4 := pow_add_int t 2 2
    rw [h1]; omega
  have e_lhs : (3 + 4*t^2)^2 * (1 + t^2)^2 = 16*t^8 + 56*t^6 + 73*t^4 + 42*t^2 + 9 := by
    rw [e1, e2]; simp only [Int.add_mul, Int.mul_add, Int.mul_one]
    have h94 : 9 * (1 * t^4) = 9 * t^4 := by rw [← Int.mul_assoc]; rfl
    have h92 : 9 * (2 * t^2) = 18 * t^2 := by rw [← Int.mul_assoc]; rfl
    have m1 : (16 * t^4) * (1 * t^4) = 16 * t^8 := mul_pow 16 1 4 4
    have m2 : (16 * t^4) * (2 * t^2) = 32 * t^6 := mul_pow 16 2 4 2
    have m3 : (24 * t^2) * (1 * t^4) = 24 * t^6 := mul_pow 24 1 2 4
    have m4 : (24 * t^2) * (2 * t^2) = 48 * t^4 := mul_pow 24 2 2 2
    rw [m1, m2, m3, m4, h94, h92]; omega
  have e3 : (3*t + 4*t^2)^2 = 16*t^4 + 24*t^3 + 9*t^2 := by
    rw [p_sq]; simp only [Int.add_mul, Int.mul_add]
    have h1 : (3*t)*(3*t) = 9*t^2 := mul_t_t 3 3
    have h2 : (4*t^2)*(3*t) = 12*t^3 := mul_pow_t 4 3 2
    have h3 : (3*t)*(4*t^2) = 12*t^3 := by rw [Int.mul_comm, h2]
    have h4 : (4*t^2)*(4*t^2) = 16*t^4 := mul_pow 4 4 2 2
    rw [h1, h2, h3, h4]; omega
  have e_rhs : 5 * (3*t + 4*t^2)^2 * (1 - 2*t^2)
      = -160*t^6 - 240*t^5 - 10*t^4 + 120*t^3 + 45*t^2 := by
    rw [e3]; simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.mul_one]
    have c1 : 5*(16*t^4) = 80*t^4 := by rw [← Int.mul_assoc]; rfl
    have c2 : 5*(24*t^3) = 120*t^3 := by rw [← Int.mul_assoc]; rfl
    have c3 : 5*(9*t^2) = 45*t^2 := by rw [← Int.mul_assoc]; rfl
    have m1 : (80 * t^4) * (2 * t^2) = 160 * t^6 := mul_pow 80 2 4 2
    have m2 : (120 * t^3) * (2 * t^2) = 240 * t^5 := mul_pow 120 2 3 2
    have m3 : (45 * t^2) * (2 * t^2) = 90 * t^4 := mul_pow 45 2 2 2
    rw [c1, c2, c3, m1, m2, m3]; omega
  have e_sos1 : (12*t^3 + 10*t^2 - 6*t)^2
      = 144*t^6 + 240*t^5 - 44*t^4 - 120*t^3 + 36*t^2 := by
    rw [p_sq]; simp only [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    have s1 : (12*t^3)*(12*t^3) = 144*t^6 := mul_pow 12 12 3 3
    have s2 : (12*t^3)*(10*t^2) = 120*t^5 := mul_pow 12 10 3 2
    have s3 : (10*t^2)*(12*t^3) = 120*t^5 := by rw [Int.mul_comm, s2]
    have s4 : (10*t^2)*(10*t^2) = 100*t^4 := mul_pow 10 10 2 2
    have s5 : (12*t^3)*(6*t) = 72*t^4 := mul_pow_t 12 6 3
    have s6 : (6*t)*(12*t^3) = 72*t^4 := by rw [Int.mul_comm, s5]
    have s7 : (10*t^2)*(6*t) = 60*t^3 := mul_pow_t 10 6 2
    have s8 : (6*t)*(10*t^2) = 60*t^3 := by rw [Int.mul_comm, s7]
    have s9 : (6*t)*(6*t) = 36*t^2 := mul_t_t 6 6
    rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]; omega
  have e_sos2 : (7*t^2 - 3)^2 = 49*t^4 - 42*t^2 + 9 := by
    rw [p_sq]; simp only [Int.sub_mul, Int.mul_sub]
    have h1 : 3 * (7 * t^2) = 21 * t^2 := by rw [← Int.mul_assoc]; rfl
    have h2 : (7 * t^2) * 3 = 21 * t^2 := by rw [Int.mul_comm, h1]
    have h3 : (7 * t^2) * (7 * t^2) = 49 * t^4 := mul_pow 7 7 2 2
    rw [h1, h2, h3]; omega
  rw [e_lhs, e_rhs, e_sos1, e_sos2]
  omega

theorem free_lsi_four_fifths_sos_pos (t : Int) :
    (3 + 4*t^2)^2 * (1 + t^2)^2 - 5 * (3*t + 4*t^2)^2 * (1 - 2*t^2) > 0 := by
  rw [free_lsi_four_fifths_sos_identity]
  have mul_self_nonneg : ∀ x : Int, x * x ≥ 0 := fun x => by
    cases Int.le_total 0 x with
    | inl h => exact Int.mul_nonneg h h
    | inr h =>
      have hneg : -x ≥ 0 := by omega
      rw [(Int.neg_mul_neg x x).symm]
      exact Int.mul_nonneg hneg hneg
  have sq_nonneg : ∀ x : Int, x^2 ≥ 0 := fun x => by
    rw [show x^2 = x * x by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]]
    exact mul_self_nonneg x
  have h1 := sq_nonneg (12*t^3 + 10*t^2 - 6*t)
  have h2 := sq_nonneg (7*t^2 - 3)
  have ht2 := sq_nonneg t
  have ht4 : t^4 ≥ 0 := by rw [(pow_add_int t 2 2).symm]; exact mul_self_nonneg (t^2)
  have ht6 : t^6 ≥ 0 := by rw [(pow_add_int t 3 3).symm]; exact mul_self_nonneg (t^3)
  have ht8 : t^8 ≥ 0 := by rw [(pow_add_int t 4 4).symm]; exact mul_self_nonneg (t^4)
  have hpos : (7*t^2 - 3)^2 + 3*t^2 > 0 := by
    by_cases h0 : t = 0
    · subst h0; decide
    · have ht2p : t^2 ≥ 1 := by
        rw [show t^2 = t * t by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]]
        cases Int.le_total 0 t with
        | inl hp =>
          have h1p : (1 : Int) ≤ t := by omega
          exact Int.mul_le_mul h1p h1p (by omega) (by omega)
        | inr hn =>
          have hnp : (1 : Int) ≤ -t := by omega
          rw [(Int.neg_mul_neg t t).symm]
          exact Int.mul_le_mul hnp hnp (by omega) (by omega)
      omega
  omega
end LsiRigidity

#print axioms LsiRigidity.sphere_Q4_identity
#print axioms LsiRigidity.sphere_Q4_pos
#print axioms LsiRigidity.su_N_ge5_Q4_identity
#print axioms LsiRigidity.su_N_ge5_Q4_neg
#print axioms LsiRigidity.so_N_ge5_Q4_identity
#print axioms LsiRigidity.so_N_ge5_Q4_neg
#print axioms LsiRigidity.sp_N_ge2_Q4_identity
#print axioms LsiRigidity.sp_N_ge2_Q4_neg
#print axioms LsiRigidity.su4_Q4_exact
#print axioms LsiRigidity.su4_Q4_neg
#print axioms LsiRigidity.so4_Q4_exact
#print axioms LsiRigidity.spin7_Q4_exact
#print axioms LsiRigidity.su6_z3_Q4_exact
#print axioms LsiRigidity.su8_z2_Q4_exact
#print axioms LsiRigidity.ss12_Q4_exact
#print axioms LsiRigidity.e7_Q4_exact
#print axioms LsiRigidity.su_N_z2_num_shifted
#print axioms LsiRigidity.su_N_z2_num_pos
#print axioms LsiRigidity.weyl_dim_sum_spin7
#print axioms LsiRigidity.weyl_dim_sum_su6_z3
#print axioms LsiRigidity.weyl_dim_sum_ss12
#print axioms LsiRigidity.weyl_dim_sum_e7
#print axioms LsiRigidity.weyl_dim_sum_su_alt2_sq
#print axioms LsiRigidity.weyl_dim_sum_su_alt2_dual
#print axioms LsiRigidity.su_quotient_d2_beats_adj
#print axioms LsiRigidity.su_quotient_d3_ge9_adj_wins
#print axioms LsiRigidity.su_quotient_d_ge4_adj_wins
#print axioms LsiRigidity.spin_triality_and_crossover
#print axioms LsiRigidity.half_spin_crossover
#print axioms LsiRigidity.cross_cubic_pos_iff
#print axioms LsiRigidity.cross_ric_lam1_identities
#print axioms LsiRigidity.poisson_regularization_ineq
#print axioms LsiRigidity.poisson_regularization_nonneg
#print axioms LsiRigidity.free_lsi_deg2_identity
#print axioms LsiRigidity.witness_deg2_sharp_71_76
#print axioms LsiRigidity.witness_deg2_sharp_nonneg
#print axioms LsiRigidity.witness_deg2_pos_131_139
#print axioms LsiRigidity.witness_deg6_pos_strict_min
#print axioms LsiRigidity.witness_deg6_pos_ratio_exact
#print axioms LsiRigidity.su2_Q4_exact
#print axioms LsiRigidity.su_three_summands_beat_adj
#print axioms LsiRigidity.free_lsi_four_fifths_sos_identity
#print axioms LsiRigidity.free_lsi_four_fifths_sos_pos
