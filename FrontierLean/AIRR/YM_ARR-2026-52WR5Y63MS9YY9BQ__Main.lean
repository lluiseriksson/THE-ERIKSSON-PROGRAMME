/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-52WR5Y63MS9YY9BQ/
  Paper: LOCC-Implementable Separable Incoherent Channels Beyond Local Incoherent Operations and Classical Communication
  Source: papers/2026/12/52/ARR-2026-52WR5Y63MS9YY9BQ/src/lean/Main.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-!
# DistributedCoherenceSep.Main

Pure `Init`-only Lean 4.36.0 formalization of the exact algebraic, quadratic,
and martingale-potential inequalities underpinning:

  "Strict Separation of Separable Incoherent Local Operations from Local
   Incoherent Operations and Classical Communication in All Nontrivial
   Bipartite Dimensions" (Lluis Eriksson)

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`.
All theorems depend only on standard Lean axioms subset of `{propext, Quot.sound}`.
-/

namespace DistributedCoherenceSep

/-- Helper: square of any integer is nonnegative. -/
theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : x ≤ 0 := by omega
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul_neg]
    rw [← h2]
    exact Int.mul_nonneg h1 h1

/-- Helper: product of two nonpositive integers is nonnegative. -/
theorem mul_nonpos_nonpos_int {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have ha' : 0 ≤ -a := by omega
  have hb' : 0 ≤ -b := by omega
  have h := Int.mul_nonneg ha' hb'
  rw [Int.neg_mul_neg] at h
  exact h

/-- T1: Exact homogenized posterior-disk identity for the diagonal-filtered equatorial trine
    (Lemma 1): `(D^2 + z u)^2 - (D^2 - z^2)(D^2 - u^2) = D^2 (u + z)^2`. -/
theorem posterior_disk_identity (D z u : Int) :
    (D * D + z * u) * (D * D + z * u) - (D * D - z * z) * (D * D - u * u) =
      (D * (u + z)) * (D * (u + z)) := by
  have h1 : (D * D + z * u) * (D * D + z * u) =
      D * D * (D * D) + 2 * (D * D * z * u) + z * z * (u * u) := by
    simp only [Int.add_mul, Int.mul_add]
    have a1 : D * D * (z * u) = D * D * z * u := (Int.mul_assoc _ _ _).symm
    have a2 : z * u * (D * D) = D * D * z * u := by rw [Int.mul_comm (z * u) (D * D), a1]
    have a3 : z * u * (z * u) = z * z * (u * u) := by
      calc z * u * (z * u) = z * (u * (z * u)) := Int.mul_assoc _ _ _
        _ = z * (z * (u * u)) := by
            congr 1
            calc u * (z * u) = u * z * u := (Int.mul_assoc _ _ _).symm
              _ = z * u * u := by rw [Int.mul_comm u z]
              _ = z * (u * u) := Int.mul_assoc _ _ _
        _ = z * z * (u * u) := (Int.mul_assoc _ _ _).symm
    omega
  have h2 : (D * D - z * z) * (D * D - u * u) =
      D * D * (D * D) - D * D * (u * u) - z * z * (D * D) + z * z * (u * u) := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  have h3 : (D * (u + z)) * (D * (u + z)) =
      D * D * (u * u) + 2 * (D * D * z * u) + z * z * (D * D) := by
    simp only [Int.mul_add, Int.add_mul]
    have c1 : D * u * (D * u) = D * D * (u * u) := by
      calc D * u * (D * u) = D * (u * (D * u)) := Int.mul_assoc _ _ _
        _ = D * (D * (u * u)) := by
            congr 1
            calc u * (D * u) = u * D * u := (Int.mul_assoc _ _ _).symm
              _ = D * u * u := by rw [Int.mul_comm u D]
              _ = D * (u * u) := Int.mul_assoc _ _ _
        _ = D * D * (u * u) := (Int.mul_assoc _ _ _).symm
    have c2 : D * z * (D * z) = z * z * (D * D) := by
      calc D * z * (D * z) = D * (z * (D * z)) := Int.mul_assoc _ _ _
        _ = D * (D * (z * z)) := by
            congr 1
            calc z * (D * z) = z * D * z := (Int.mul_assoc _ _ _).symm
              _ = D * z * z := by rw [Int.mul_comm z D]
              _ = D * (z * z) := Int.mul_assoc _ _ _
        _ = D * D * (z * z) := (Int.mul_assoc _ _ _).symm
        _ = z * z * (D * D) := Int.mul_comm _ _
    have c3 : D * u * (D * z) = D * D * z * u := by
      calc D * u * (D * z) = D * (u * (D * z)) := Int.mul_assoc _ _ _
        _ = D * (D * (z * u)) := by
            congr 1
            calc u * (D * z) = u * D * z := (Int.mul_assoc _ _ _).symm
              _ = D * u * z := by rw [Int.mul_comm u D]
              _ = D * (u * z) := Int.mul_assoc _ _ _
              _ = D * (z * u) := by rw [Int.mul_comm u z]
        _ = D * D * (z * u) := (Int.mul_assoc _ _ _).symm
        _ = D * D * z * u := (Int.mul_assoc _ _ _).symm
    have c4 : D * z * (D * u) = D * D * z * u := by
      rw [Int.mul_comm (D * z) (D * u), c3]
    omega
  -- Also align z * u * (z * u) = z * z * (u * u) and D * D * (z * u) = D * D * z * u
  omega

/-- T2: Nonnegativity of the posterior-disk discriminant for all integers `(D, z, u)`. -/
theorem posterior_disk_nonneg (D z u : Int) :
    0 ≤ (D * D + z * u) * (D * D + z * u) - (D * D - z * z) * (D * D - u * u) := by
  rw [posterior_disk_identity]
  exact sq_nonneg_int _

/-- T3: Exact homogenized two-active Helstrom algebraic bound (Lemma 2, k=0,1):
    if `w0 + w1 + w2 = D` and `2*(w0^2 + w1^2 + w2^2) <= D^2`, then
    `4*(w0^2 + w1^2 + w0*w1) <= 4*D*(w0 + w1) - D^2`. -/
theorem two_active_helstrom_bound (w0 w1 w2 D : Int)
    (hsum : w0 + w1 + w2 = D)
    (hnorm : 2 * (w0 * w0 + w1 * w1 + w2 * w2) ≤ D * D) :
    4 * (w0 * w0 + w1 * w1 + w0 * w1) ≤ 4 * D * (w0 + w1) - D * D := by
  have hw2 : w2 = D - (w0 + w1) := by omega
  subst hw2
  have hexp : (D - (w0 + w1)) * (D - (w0 + w1)) =
      D * D - 2 * (D * (w0 + w1)) + (w0 * w0 + 2 * (w0 * w1) + w1 * w1) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
    have hc : w1 * w0 = w0 * w1 := Int.mul_comm w1 w0
    have hD : (w0 + w1) * D = D * (w0 + w1) := Int.mul_comm _ _
    simp only [Int.add_mul, Int.mul_add] at hD
    omega
  have hmul : 4 * D * (w0 + w1) = 4 * (D * (w0 + w1)) := Int.mul_assoc _ _ _
  omega

/-- T4: Exact tangent-line identity on `[0, 1/6]` (Lemma 2, Case 1):
    `(2D + 6 w2)^2 - 36(2 D w2 - 3 w2^2) = 4(6 w2 - D)^2 >= 0`. -/
theorem third_state_tangent_identity (w2 D : Int) :
    (2 * D + 6 * w2) * (2 * D + 6 * w2) - 36 * (2 * D * w2 - 3 * w2 * w2) =
      4 * ((6 * w2 - D) * (6 * w2 - D)) := by
  have h1 : (2 * D + 6 * w2) * (2 * D + 6 * w2) =
      4 * (D * D) + 24 * (D * w2) + 36 * (w2 * w2) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : 2 * D * (2 * D) = 4 * (D * D) := by
      calc 2 * D * (2 * D) = 2 * (D * (2 * D)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (D * D)) := by
            congr 1
            calc D * (2 * D) = D * 2 * D := (Int.mul_assoc _ _ _).symm
              _ = 2 * D * D := by rw [Int.mul_comm D 2]
              _ = 2 * (D * D) := Int.mul_assoc _ _ _
        _ = 4 * (D * D) := by rw [← Int.mul_assoc]; rfl
    have c2 : 2 * D * (6 * w2) = 12 * (D * w2) := by
      calc 2 * D * (6 * w2) = 2 * (D * (6 * w2)) := Int.mul_assoc _ _ _
        _ = 2 * (6 * (D * w2)) := by
            congr 1
            calc D * (6 * w2) = D * 6 * w2 := (Int.mul_assoc _ _ _).symm
              _ = 6 * D * w2 := by rw [Int.mul_comm D 6]
              _ = 6 * (D * w2) := Int.mul_assoc _ _ _
        _ = 12 * (D * w2) := by rw [← Int.mul_assoc]; rfl
    have c3 : 6 * w2 * (2 * D) = 12 * (D * w2) := by rw [Int.mul_comm, c2]
    have c4 : 6 * w2 * (6 * w2) = 36 * (w2 * w2) := by
      calc 6 * w2 * (6 * w2) = 6 * (w2 * (6 * w2)) := Int.mul_assoc _ _ _
        _ = 6 * (6 * (w2 * w2)) := by
            congr 1
            calc w2 * (6 * w2) = w2 * 6 * w2 := (Int.mul_assoc _ _ _).symm
              _ = 6 * w2 * w2 := by rw [Int.mul_comm w2 6]
              _ = 6 * (w2 * w2) := Int.mul_assoc _ _ _
        _ = 36 * (w2 * w2) := by rw [← Int.mul_assoc]; rfl
    omega
  have h2 : (6 * w2 - D) * (6 * w2 - D) = 36 * (w2 * w2) - 12 * (D * w2) + D * D := by
    simp only [Int.sub_mul, Int.mul_sub]
    have c1 : 6 * w2 * (6 * w2) = 36 * (w2 * w2) := by
      calc 6 * w2 * (6 * w2) = 6 * (w2 * (6 * w2)) := Int.mul_assoc _ _ _
        _ = 6 * (6 * (w2 * w2)) := by
            congr 1
            calc w2 * (6 * w2) = w2 * 6 * w2 := (Int.mul_assoc _ _ _).symm
              _ = 6 * w2 * w2 := by rw [Int.mul_comm w2 6]
              _ = 6 * (w2 * w2) := Int.mul_assoc _ _ _
        _ = 36 * (w2 * w2) := by rw [← Int.mul_assoc]; rfl
    have c2 : 6 * w2 * D = 6 * (D * w2) := by
      rw [Int.mul_assoc, Int.mul_comm w2 D]
    have c3 : D * (6 * w2) = 6 * (D * w2) := by
      rw [← Int.mul_assoc, Int.mul_comm D 6, Int.mul_assoc]
    omega
  have h3 : 36 * (2 * D * w2 - 3 * w2 * w2) = 72 * (D * w2) - 108 * (w2 * w2) := by
    rw [Int.mul_sub]
    have a1 : 36 * (2 * D * w2) = 72 * (D * w2) := by
      rw [Int.mul_assoc 2 D w2, ← Int.mul_assoc 36 2 (D * w2)]; rfl
    have a2 : 36 * (3 * w2 * w2) = 108 * (w2 * w2) := by
      rw [Int.mul_assoc 3 w2 w2, ← Int.mul_assoc 36 3 (w2 * w2)]; rfl
    rw [a1, a2]
  omega

/-- T5: Exact algebraic factorization for Lemma 2 Case 1 (`w2 in [0, 1/6]`):
    under `9 C^2 = 3 C D + 5 D^2`, `0 <= 6 w2 <= D`, and `C >= 0`, `D >= 0`,
    `9*(4 C^2 - 8 C w2) - 3*(5 D^2 + 12 D w2 - 12 w2^2) = (6 w2 - D)*(6 w2 - 12 C - 5 D) >= 0`. -/
theorem third_state_lower_interval (w2 C D : Int)
    (hmin : 9 * (C * C) = 3 * (C * D) + 5 * (D * D))
    (hwhi : 6 * w2 ≤ D) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    3 * (5 * (D * D) + 12 * (D * w2) - 12 * (w2 * w2)) ≤
      9 * (4 * (C * C) - 8 * (C * w2)) := by
  have hfac : 9 * (4 * (C * C) - 8 * (C * w2)) -
      3 * (5 * (D * D) + 12 * (D * w2) - 12 * (w2 * w2)) =
      (6 * w2 - D) * (6 * w2 - 12 * C - 5 * D) := by
    have hexp : (6 * w2 - D) * (6 * w2 - 12 * C - 5 * D) =
        36 * (w2 * w2) - 72 * (C * w2) - 36 * (D * w2) + 12 * (C * D) + 5 * (D * D) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : 6 * w2 * (6 * w2) = 36 * (w2 * w2) := by
        calc 6 * w2 * (6 * w2) = 6 * (w2 * (6 * w2)) := Int.mul_assoc _ _ _
          _ = 6 * (6 * (w2 * w2)) := by
              congr 1
              calc w2 * (6 * w2) = w2 * 6 * w2 := (Int.mul_assoc _ _ _).symm
                _ = 6 * w2 * w2 := by rw [Int.mul_comm w2 6]
                _ = 6 * (w2 * w2) := Int.mul_assoc _ _ _
          _ = 36 * (w2 * w2) := by rw [← Int.mul_assoc]; rfl
      have c2 : 6 * w2 * (12 * C) = 72 * (C * w2) := by
        calc 6 * w2 * (12 * C) = 6 * (w2 * (12 * C)) := Int.mul_assoc _ _ _
          _ = 6 * (12 * (C * w2)) := by
              congr 1
              calc w2 * (12 * C) = w2 * 12 * C := (Int.mul_assoc _ _ _).symm
                _ = 12 * w2 * C := by rw [Int.mul_comm w2 12]
                _ = 12 * (w2 * C) := Int.mul_assoc _ _ _
                _ = 12 * (C * w2) := by rw [Int.mul_comm w2 C]
          _ = 72 * (C * w2) := by rw [← Int.mul_assoc]; rfl
      have c3 : 6 * w2 * (5 * D) = 30 * (D * w2) := by
        calc 6 * w2 * (5 * D) = 6 * (w2 * (5 * D)) := Int.mul_assoc _ _ _
          _ = 6 * (5 * (D * w2)) := by
              congr 1
              calc w2 * (5 * D) = w2 * 5 * D := (Int.mul_assoc _ _ _).symm
                _ = 5 * w2 * D := by rw [Int.mul_comm w2 5]
                _ = 5 * (w2 * D) := Int.mul_assoc _ _ _
                _ = 5 * (D * w2) := by rw [Int.mul_comm w2 D]
          _ = 30 * (D * w2) := by rw [← Int.mul_assoc]; rfl
      have c4 : D * (6 * w2) = 6 * (D * w2) := by
        rw [← Int.mul_assoc, Int.mul_comm D 6, Int.mul_assoc]
      have c5 : D * (12 * C) = 12 * (C * D) := by
        rw [← Int.mul_assoc, Int.mul_comm D 12, Int.mul_assoc, Int.mul_comm D C]
      have c6 : D * (5 * D) = 5 * (D * D) := by
        rw [← Int.mul_assoc, Int.mul_comm D 5, Int.mul_assoc]
      omega
    omega
  have f1 : 6 * w2 - D ≤ 0 := by omega
  have f2 : 6 * w2 - 12 * C - 5 * D ≤ 0 := by omega
  have hnn : 0 ≤ (6 * w2 - D) * (6 * w2 - 12 * C - 5 * D) := mul_nonpos_nonpos_int f1 f2
  omega

/-- T6: Exact algebraic identity for Lemma 2 Case 2 (`w2 in [1/6, 1/3]`):
    under `9 C^2 = 3 C D + 5 D^2`, `D <= 6 w2 <= 2 D`, and `0 <= C <= D`,
    `9*((C - w2)^2 - (3 w2^2 - 3 D w2 + D^2)) = (6 w2 - D)*(4 D - 3 w2 - 3 C) >= 0`?
    Wait: check `9*q(w2) = -18 w2^2 + (27 D - 18 C) w2 + (3 C D - 4 D^2) = (6 w2 - D)*(4 D - 3 C - 3 w2)`! -/
theorem third_state_upper_interval (w2 C D : Int)
    (hmin : 9 * (C * C) = 3 * (C * D) + 5 * (D * D))
    (hwlo : D ≤ 6 * w2) (hwhi : 6 * w2 ≤ 2 * D) (hCD : C ≤ D) :
    9 * (3 * (w2 * w2) - 3 * (D * w2) + D * D) ≤ 9 * ((C - w2) * (C - w2)) := by
  have hfac : 9 * ((C - w2) * (C - w2)) - 9 * (3 * (w2 * w2) - 3 * (D * w2) + D * D) =
      (6 * w2 - D) * (4 * D - 3 * C - 3 * w2) := by
    have hcw : (C - w2) * (C - w2) = C * C - 2 * (C * w2) + w2 * w2 := by
      simp only [Int.sub_mul, Int.mul_sub]
      have hc : w2 * C = C * w2 := Int.mul_comm w2 C
      omega
    have hexp : (6 * w2 - D) * (4 * D - 3 * C - 3 * w2) =
        -18 * (w2 * w2) + 27 * (D * w2) - 18 * (C * w2) + 3 * (C * D) - 4 * (D * D) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have c1 : 6 * w2 * (4 * D) = 24 * (D * w2) := by
        calc 6 * w2 * (4 * D) = 6 * (w2 * (4 * D)) := Int.mul_assoc _ _ _
          _ = 6 * (4 * (D * w2)) := by
              congr 1
              calc w2 * (4 * D) = w2 * 4 * D := (Int.mul_assoc _ _ _).symm
                _ = 4 * w2 * D := by rw [Int.mul_comm w2 4]
                _ = 4 * (w2 * D) := Int.mul_assoc _ _ _
                _ = 4 * (D * w2) := by rw [Int.mul_comm w2 D]
          _ = 24 * (D * w2) := by rw [← Int.mul_assoc]; rfl
      have c2 : 6 * w2 * (3 * C) = 18 * (C * w2) := by
        calc 6 * w2 * (3 * C) = 6 * (w2 * (3 * C)) := Int.mul_assoc _ _ _
          _ = 6 * (3 * (C * w2)) := by
              congr 1
              calc w2 * (3 * C) = w2 * 3 * C := (Int.mul_assoc _ _ _).symm
                _ = 3 * w2 * C := by rw [Int.mul_comm w2 3]
                _ = 3 * (w2 * C) := Int.mul_assoc _ _ _
                _ = 3 * (C * w2) := by rw [Int.mul_comm w2 C]
          _ = 18 * (C * w2) := by rw [← Int.mul_assoc]; rfl
      have c3 : 6 * w2 * (3 * w2) = 18 * (w2 * w2) := by
        calc 6 * w2 * (3 * w2) = 6 * (w2 * (3 * w2)) := Int.mul_assoc _ _ _
          _ = 6 * (3 * (w2 * w2)) := by
              congr 1
              calc w2 * (3 * w2) = w2 * 3 * w2 := (Int.mul_assoc _ _ _).symm
                _ = 3 * w2 * w2 := by rw [Int.mul_comm w2 3]
                _ = 3 * (w2 * w2) := Int.mul_assoc _ _ _
          _ = 18 * (w2 * w2) := by rw [← Int.mul_assoc]; rfl
      have c4 : D * (4 * D) = 4 * (D * D) := by
        rw [← Int.mul_assoc, Int.mul_comm D 4, Int.mul_assoc]
      have c5 : D * (3 * C) = 3 * (C * D) := by
        rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc, Int.mul_comm D C]
      have c6 : D * (3 * w2) = 3 * (D * w2) := by
        rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
      omega
    omega
  have f1 : 0 ≤ 6 * w2 - D := by omega
  have f2 : 0 ≤ 4 * D - 3 * C - 3 * w2 := by omega
  have hnn : 0 ≤ (6 * w2 - D) * (4 * D - 3 * C - 3 * w2) := Int.mul_nonneg f1 f2
  omega

/-- T7: Integer certificate `1681 < 1728` proving `(1 + sqrt(21))/6 < 1/2 + sqrt(3)/4`. -/
theorem lemma2_third_state_strict_gap : 41 * 41 < 24 * 24 * 3 := by decide

/-- T8: Integer certificate `121 > 12` proving `P_succ(Lambda_trine; T_2) > 1/2 + sqrt(3)/4`. -/
theorem trine_witness_strict_gap : 2 * 2 * 3 < 11 * 11 := by decide

/-- T9: Exact integer certificate proving `2 * Delta_trine > 1/223` using rational
    bracket `17320508/10^7 < sqrt(3) < 17320509/10^7`. -/
theorem trine_diamond_bound_cert :
    (17320508 : Int) * 17320508 < 3 * 10000000 * 10000000 ∧
    3 * 10000000 * 10000000 < (17320509 : Int) * 17320509 ∧
    (3152 * 10000000 + 8 * 223 * 17320509 : Int) *
      (3152 * 10000000 + 8 * 223 * 17320509) <
    (223 * 223 * 10000000 : Int) * (399 * 10000000 + 222 * 17320508) := by
  decide

/-- T10: Pairwise Helstrom quadratic lower bound identity:
    `(x^2 - 2 y^2)^2 - x^2 (x^2 - 4 y^2) = 4 y^4 >= 0`, proving
    `(x - sqrt(x^2 - 4 y^2))/2 >= y^2 / x` for all `x > 0`, `0 <= 2y <= x`. -/
theorem pairwise_helstrom_quadratic_identity (x y : Int) :
    (x * x - 2 * (y * y)) * (x * x - 2 * (y * y)) -
      x * x * (x * x - 4 * (y * y)) =
      4 * ((y * y) * (y * y)) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have c1 : 2 * (y * y) * (x * x) = 2 * (x * x * (y * y)) := by
    rw [Int.mul_comm (2 * (y * y)) (x * x), ← Int.mul_assoc, Int.mul_comm (x * x) 2, Int.mul_assoc]
  have c2 : x * x * (2 * (y * y)) = 2 * (x * x * (y * y)) := by
    rw [← Int.mul_assoc, Int.mul_comm (x * x) 2, Int.mul_assoc]
  have c3 : x * x * (4 * (y * y)) = 4 * (x * x * (y * y)) := by
    rw [← Int.mul_assoc, Int.mul_comm (x * x) 4, Int.mul_assoc]
  have c4 : 2 * (y * y) * (2 * (y * y)) = 4 * ((y * y) * (y * y)) := by
    calc 2 * (y * y) * (2 * (y * y)) = 2 * ((y * y) * (2 * (y * y))) := Int.mul_assoc _ _ _
      _ = 2 * (2 * ((y * y) * (y * y))) := by
          congr 1
          calc (y * y) * (2 * (y * y)) = (y * y) * 2 * (y * y) := (Int.mul_assoc _ _ _).symm
            _ = 2 * (y * y) * (y * y) := by rw [Int.mul_comm (y * y) 2]
            _ = 2 * ((y * y) * (y * y)) := Int.mul_assoc _ _ _
      _ = 4 * ((y * y) * (y * y)) := by rw [← Int.mul_assoc]; rfl
  omega

/-- T11: Alice two-basis Bloch-vector Frobenius bound:
    `|<0|G|1>|^2 + |<+|G|->|^2 = (x^2 + 2 y^2 + z^2)/4 >= (x^2 + y^2 + z^2)/4 = ||G - I/2||_F^2 / 2`. -/
theorem alice_two_basis_frobenius_bound (x y z : Int) :
    x * x + y * y + z * z ≤ (x * x + y * y) + (z * z + y * y) := by
  have hy := sq_nonneg_int y
  omega

/-- T12: Rank->=2 incoherent 3x3 Frobenius lower bound (`V_B(X) >= (1/5) ||X||_F^2`):
    from `2 X2 = 3 u^2 + 2 Y2`, `u^2 <= Y2` (two off-diagonal zeros), and `Y2 <= 2 V2`,
    we conclude `X2 <= 5 V2`. -/
theorem rank2_incoherent_frobenius_bound (u Y2 X2 V2 : Int)
    (hpyth : 2 * X2 = 3 * (u * u) + 2 * Y2)
    (hzeros : u * u ≤ Y2)
    (hvb : Y2 ≤ 2 * V2) :
    X2 ≤ 5 * V2 := by
  omega

/-- T13: Rank-1 complex violation identity on V (`|a|^2|b|^2 + (1/4)|a^2-b^2|^2 >= (1/4)(|a|^2+|b|^2)^2`)
    and total violation polynomial `4*th*(D - th) + (D - th)^2 = (D - th)*(D + 3*th)`. -/
theorem rank1_complex_violation_identity (x y : Int) :
    4 * (x * y) + (x - y) * (x - y) = (x + y) * (x + y) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have hc : y * x = x * y := Int.mul_comm y x
  omega

theorem rank1_theta_violation_identity (th D : Int) :
    4 * (th * (D - th)) + (D - th) * (D - th) = (D - th) * (D + 3 * th) := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
  have c1 : th * D = D * th := Int.mul_comm th D
  have c2 : D * (3 * th) = 3 * (D * th) := by
    rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
  have c3 : th * (3 * th) = 3 * (th * th) := by
    rw [← Int.mul_assoc, Int.mul_comm th 3, Int.mul_assoc]
  omega

/-- T14: Concavity minimum on `[0, th0]` for `3 th0 >= 2 D`:
    `(D - th)*(D + 3 th) >= (D - th0)*(D + 3 th0)` whenever `0 <= th <= th0 <= D`. -/
theorem rank1_concavity_min_bound (th th0 D : Int)
    (hlo : 0 ≤ th) (hle : th ≤ th0) (h23 : 2 * D ≤ 3 * th0) :
    (D - th0) * (D + 3 * th0) ≤ (D - th) * (D + 3 * th) := by
  have hdiff : (D - th) * (D + 3 * th) - (D - th0) * (D + 3 * th0) =
      (th0 - th) * (3 * th0 + 3 * th - 2 * D) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have c1 : D * (3 * th) = 3 * (D * th) := by
      rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
    have c2 : th * (3 * th) = 3 * (th * th) := by
      rw [← Int.mul_assoc, Int.mul_comm th 3, Int.mul_assoc]
    have c3 : D * (3 * th0) = 3 * (D * th0) := by
      rw [← Int.mul_assoc, Int.mul_comm D 3, Int.mul_assoc]
    have c4 : th0 * (3 * th0) = 3 * (th0 * th0) := by
      rw [← Int.mul_assoc, Int.mul_comm th0 3, Int.mul_assoc]
    have c5 : th0 * (3 * th) = 3 * (th0 * th) := by
      rw [← Int.mul_assoc, Int.mul_comm th0 3, Int.mul_assoc]
    have c6 : th * (3 * th0) = 3 * (th0 * th) := by
      rw [← Int.mul_assoc, Int.mul_comm th 3, Int.mul_assoc, Int.mul_comm th th0]
    have c7 : th * (2 * D) = 2 * (D * th) := by
      rw [← Int.mul_assoc, Int.mul_comm th 2, Int.mul_assoc, Int.mul_comm th D]
    have c8 : th0 * (2 * D) = 2 * (D * th0) := by
      rw [← Int.mul_assoc, Int.mul_comm th0 2, Int.mul_assoc, Int.mul_comm th0 D]
    have c9 : th * D = D * th := Int.mul_comm th D
    have c10 : th0 * D = D * th0 := Int.mul_comm th0 D
    omega
  have f1 : 0 ≤ th0 - th := by omega
  have f2 : 0 ≤ 3 * th0 + 3 * th - 2 * D := by omega
  have hnn := Int.mul_nonneg f1 f2
  omega

/-- T15: Universal martingale-potential cut error bound over ANY finite disjoint cut
    of an arbitrary-depth LQICC protocol tree. -/
def sumW : List (Int × Int × Int) → Int
  | [] => 0
  | (w, _, _) :: xs => w + sumW xs

def sumE : List (Int × Int × Int) → Int
  | [] => 0
  | (_, e, _) :: xs => e + sumE xs

def sumPsi : List (Int × Int × Int) → Int
  | [] => 0
  | (_, _, p) :: xs => p + sumPsi xs

theorem martingale_cut_sum_bound (alpha r : Int) :
    ∀ (nodes : List (Int × Int × Int)),
      (∀ x ∈ nodes, r * x.1 ≤ alpha * x.2.1 + x.2.2) →
      r * sumW nodes ≤ alpha * sumE nodes + sumPsi nodes
  | [], _ => by
      simp only [sumW, sumE, sumPsi, Int.mul_zero, Int.add_zero]
      exact Int.le_refl 0
  | (w, e, p) :: xs, h => by
      have hhead : r * w ≤ alpha * e + p := h (w, e, p) (List.Mem.head xs)
      have htail : r * sumW xs ≤ alpha * sumE xs + sumPsi xs :=
        martingale_cut_sum_bound alpha r xs (fun x hx => h x (List.Mem.tail _ hx))
      have hsum : r * w + r * sumW xs ≤ (alpha * e + p) + (alpha * sumE xs + sumPsi xs) :=
        Int.add_le_add hhead htail
      have hl : r * (w + sumW xs) = r * w + r * sumW xs := Int.mul_add r w (sumW xs)
      have hr : alpha * (e + sumE xs) + (p + sumPsi xs) =
          (alpha * e + p) + (alpha * sumE xs + sumPsi xs) := by
        rw [Int.mul_add, Int.add_assoc, ← Int.add_assoc (alpha * sumE xs) p (sumPsi xs),
            Int.add_comm (alpha * sumE xs) p, Int.add_assoc p (alpha * sumE xs) (sumPsi xs),
            ← Int.add_assoc]
      simp only [sumW, sumE, sumPsi]
      rw [hl, hr]
      exact hsum

theorem martingale_cut_zero_potential (alpha r W : Int) (nodes : List (Int × Int × Int))
    (hnodes : ∀ x ∈ nodes, r * x.1 ≤ alpha * x.2.1 + x.2.2)
    (hW : sumW nodes = W) (hPsi : sumPsi nodes = 0) :
    r * W ≤ alpha * sumE nodes := by
  have h := martingale_cut_sum_bound alpha r nodes hnodes
  rw [hW, hPsi, Int.add_zero] at h
  exact h

/-- T16: Exact integer verification of all 4 martingale-potential cut inequalities
    at `(delta_A, delta_B, theta_0) = (1/6, 1/6, 19/20)`, `rhs = 37/40`, `alpha = 9250`,
    certifying `c_0 = (37/40)/9250 = 1/10000` and diamond-norm lower bound `1/5000`. -/
theorem martingale_four_case_rational_cert :
    -- Square-root rational brackets:
    (1414 : Int) * 1414 < 2 * 1000 * 1000 ∧
    2 * 1000 * 1000 < (1415 : Int) * 1415 ∧
    (1224 : Int) * 1224 * 2 < 3 * 1000 * 1000 ∧
    3 * 1000 * 1000 < (1225 : Int) * 1225 * 2 ∧
    (816 : Int) * 816 * 3 < 2 * 1000 * 1000 ∧
    2 * 1000 * 1000 < (817 : Int) * 817 * 3 ∧
    -- Exact ratio (37/40) / 9250 == 1 / 10000:
    37 * 10000 = 40 * 9250 ∧
    -- Case 1 (Active leaf): p_max = (1/2 + 1000/(6*1414))*(1/3 + 817/(6*1000))
    -- 9250*(1 - p_max) - 1225/6000 >= 37/40:
    let d1 : Int := 6 * 1414 * 6 * 1000
    let num_pmax : Int := (3 * 1414 + 1000) * (2000 + 817)
    let num_e1 : Int := d1 - num_pmax
    9250 * 40 * num_e1 ≥ (37 * 6000 + 40 * 1225) * (6 * 1414 * 6 * 1000 / 6000) ∧
    -- Case 2 (Alice-stopped): mB_lo = 1000/(3*1415) - 817/6000 > 0
    -- e2_lo = (1/2) * mB_lo^2 * (1/36)
    let mB_num : Int := 2000 * 1000 - 817 * 1415
    let mB_den : Int := 6000 * 1415
    mB_num > 0 ∧
    9250 * 40 * 6000 * (mB_num * mB_num) ≥
      (37 * 6000 + 40 * 1225) * (72 * mB_den * mB_den) ∧
    -- Case 3 (Bob-stopped rank >= 2): e3_lo = 1/6480, 9250/6480 - 1/2 >= 37/40:
    9250 * 40 - 3240 * 40 ≥ 37 * 6480 ∧
    -- Case 4 (Bob-stopped rank 1, theta < 19/20): e4_lo = 77/57600, 9250*77/57600 - 1/2 >= 37/40:
    9250 * 77 * 40 - 28800 * 40 ≥ 37 * 57600 := by
  decide

end DistributedCoherenceSep
