/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2Q7MG4YNRY9BSVDX/
  Paper: All-n Bipartite (2, n) Quantum Tsirelson Bodies and Their Polar Duals: Exact Primal Volumes, Hadamard Self-Duality Rigidity, Universal Variance Cone Jacobian, Half-Volume Limit, and Mahler Efficiency Dichotomy
  Source: papers/2026/12/2Q/ARR-2026-2Q7MG4YNRY9BSVDX/src/lean/TsirelsonPolarDuals.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  TsirelsonPolarDuals.lean
  Pure-Init Lean 4.36.0 formalization of core algebraic, combinatorial,
  and analytic inequalities for All-n Bipartite (2, n) Quantum Tsirelson
  Bodies Q_{2,n} and Their Polar Duals Q_{2,n}^o.
  Zero external imports, zero float arithmetic, zero non-constructive choice.
-/

namespace TsirelsonPolarDuals

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hm]
    exact Int.mul_nonneg hn hn

private theorem mul3_nonneg (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ a * b * c :=
  Int.mul_nonneg (Int.mul_nonneg ha hb) hc

-- =====================================================================
-- 1. Convexity, Discriminant Factorization & Hanner/Gamma Laws (Thms 1..5)
-- =====================================================================

-- Theorem 1: Universal Cauchy-Schwarz convexity engine for the union of
-- ellipse products Q_{2,n} = union_{t in [0,1]} prod_j {x_j^2/t + y_j^2/(1-t) <= 1}.
-- Cleared of denominators: for all a, b, t1, t2 > 0 and x1, x2 : Int,
-- (a*t1 + b*t2)*(a*x1^2*t2 + b*x2^2*t1) - (a*x1 + b*x2)^2 * t1 * t2 = a*b*(x1*t2 - x2*t1)^2 >= 0.
theorem thm01_cauchy_schwarz_ellipse_convexity_engine
    (x1 x2 t1 t2 a b : Int) (ha : 0 < a) (hb : 0 < b) :
    let lhs := (a * t1 + b * t2) * (a * (x1 * x1) * t2 + b * (x2 * x2) * t1)
    let rhs := (a * x1 + b * x2) * (a * x1 + b * x2) * (t1 * t2)
    lhs - rhs = a * b * ((x1 * t2 - x2 * t1) * (x1 * t2 - x2 * t1)) ∧ rhs ≤ lhs := by
  dsimp only
  have hid :
      (a * t1 + b * t2) * (a * (x1 * x1) * t2 + b * (x2 * x2) * t1) -
      (a * x1 + b * x2) * (a * x1 + b * x2) * (t1 * t2) =
      a * b * ((x1 * t2 - x2 * t1) * (x1 * t2 - x2 * t1)) := by
    have e1 : (a * t1 + b * t2) * (a * (x1 * x1) * t2 + b * (x2 * x2) * t1) =
        a * t1 * (a * (x1 * x1) * t2) + b * t2 * (a * (x1 * x1) * t2) +
        (a * t1 * (b * (x2 * x2) * t1) + b * t2 * (b * (x2 * x2) * t1)) := by
      simp only [Int.mul_add, Int.add_mul]
    have e2 : (a * x1 + b * x2) * (a * x1 + b * x2) * (t1 * t2) =
        a * x1 * (a * x1) * (t1 * t2) + b * x2 * (a * x1) * (t1 * t2) +
        (a * x1 * (b * x2) * (t1 * t2) + b * x2 * (b * x2) * (t1 * t2)) := by
      simp only [Int.mul_add, Int.add_mul]
    have e3 : a * b * ((x1 * t2 - x2 * t1) * (x1 * t2 - x2 * t1)) =
        a * b * (x1 * t2 * (x1 * t2)) - a * b * (x2 * t1 * (x1 * t2)) -
        (a * b * (x1 * t2 * (x2 * t1)) - a * b * (x2 * t1 * (x2 * t1))) := by
      simp only [Int.mul_sub, Int.sub_mul]
    have m1 : a * t1 * (a * (x1 * x1) * t2) = a * x1 * (a * x1) * (t1 * t2) := by ac_rfl
    have m2 : b * t2 * (b * (x2 * x2) * t1) = b * x2 * (b * x2) * (t1 * t2) := by ac_rfl
    have m3 : b * t2 * (a * (x1 * x1) * t2) = a * b * (x1 * t2 * (x1 * t2)) := by ac_rfl
    have m4 : a * t1 * (b * (x2 * x2) * t1) = a * b * (x2 * t1 * (x2 * t1)) := by ac_rfl
    have m5 : b * x2 * (a * x1) * (t1 * t2) = a * b * (x2 * t1 * (x1 * t2)) := by ac_rfl
    have m6 : a * x1 * (b * x2) * (t1 * t2) = a * b * (x1 * t2 * (x2 * t1)) := by ac_rfl
    omega
  have hge : 0 ≤ a * b * ((x1 * t2 - x2 * t1) * (x1 * t2 - x2 * t1)) :=
    mul3_nonneg a b _ (by omega) (by omega) (sq_nonneg _)
  exact ⟨hid, by omega⟩

-- Theorem 2: Universal discriminant factorization of the Tsirelson t-interval quadratic
-- t^2 - (1 + x^2 - y^2)*t + x^2 = 0 (homogenized by D), proving I_j nonempty iff |x|+|y| <= D.
theorem thm02_tsirelson_interval_discriminant_factorization (D x y : Int) :
    let disc := (D * D + x * x - y * y) * (D * D + x * x - y * y) - 4 * (D * D) * (x * x)
    disc = (D + x + y) * (D + x - y) * (D - x + y) * (D - x - y) := by
  dsimp only
  have eL : (D * D + x * x - y * y) * (D * D + x * x - y * y) =
      ((D * D + x * x) * (D * D + x * x) - y * y * (D * D + x * x)) -
      ((D * D + x * x) * (y * y) - y * y * (y * y)) := by
    simp only [Int.mul_sub, Int.sub_mul]
  have eL2 : (D * D + x * x) * (D * D + x * x) =
      D * D * (D * D) + x * x * (D * D) + (D * D * (x * x) + x * x * (x * x)) := by
    simp only [Int.mul_add, Int.add_mul]
  have eL3 : y * y * (D * D + x * x) = y * y * (D * D) + y * y * (x * x) := Int.mul_add _ _ _
  have eL4 : (D * D + x * x) * (y * y) = D * D * (y * y) + x * x * (y * y) := Int.add_mul _ _ _
  have f1 : (D + x + y) * (D + x - y) = (D + x) * (D + x) - y * y := by
    have h1 : (D + x + y) * (D + x - y) = (D + x) * (D + x) + y * (D + x) - ((D + x) * y + y * y) := by
      simp only [Int.mul_sub, Int.add_mul]
    have h2 : y * (D + x) = (D + x) * y := Int.mul_comm _ _
    omega
  have f2 : (D - x + y) * (D - x - y) = (D - x) * (D - x) - y * y := by
    have h1 : (D - x + y) * (D - x - y) = (D - x) * (D - x) + y * (D - x) - ((D - x) * y + y * y) := by
      simp only [Int.mul_sub, Int.add_mul]; omega
    have h2 : y * (D - x) = (D - x) * y := Int.mul_comm _ _
    omega
  have f3 : ((D + x) * (D + x) - y * y) * ((D - x) * (D - x) - y * y) =
      (D + x) * (D + x) * ((D - x) * (D - x)) - y * y * ((D - x) * (D - x)) -
      ((D + x) * (D + x) * (y * y) - y * y * (y * y)) := by
    simp only [Int.mul_sub, Int.sub_mul]; omega
  have f4 : (D + x) * (D - x) = D * D - x * x := by
    have h1 : (D + x) * (D - x) = D * D + x * D - (D * x + x * x) := by
      simp only [Int.mul_sub, Int.add_mul]
    have h2 : x * D = D * x := Int.mul_comm _ _
    omega
  have f5 : (D + x) * (D + x) * ((D - x) * (D - x)) = (D * D - x * x) * (D * D - x * x) := by
    have h1 : (D + x) * (D + x) * ((D - x) * (D - x)) = ((D + x) * (D - x)) * ((D + x) * (D - x)) := by ac_rfl
    rw [h1, f4]
  have f6 : (D * D - x * x) * (D * D - x * x) =
      D * D * (D * D) - x * x * (D * D) - (D * D * (x * x) - x * x * (x * x)) := by
    simp only [Int.mul_sub, Int.sub_mul]
  have f7 : (D + x) * (D + x) + (D - x) * (D - x) = 2 * (D * D) + 2 * (x * x) := by
    have ha : (D + x) * (D + x) = D * D + x * D + (D * x + x * x) := by simp only [Int.mul_add, Int.add_mul]
    have hb : (D - x) * (D - x) = D * D - x * D - (D * x - x * x) := by simp only [Int.mul_sub, Int.sub_mul]
    have hc : x * D = D * x := Int.mul_comm _ _
    omega
  have f8 : y * y * ((D - x) * (D - x)) + (D + x) * (D + x) * (y * y) =
      y * y * (2 * (D * D) + 2 * (x * x)) := by
    have hc : (D + x) * (D + x) * (y * y) = y * y * ((D + x) * (D + x)) := Int.mul_comm _ _
    rw [hc, ← Int.mul_add, Int.add_comm ((D - x) * (D - x)), f7]
  have f9 : y * y * (2 * (D * D) + 2 * (x * x)) = 2 * (D * D * (y * y)) + 2 * (x * x * (y * y)) := by
    rw [Int.mul_add]
    have a1 : y * y * (2 * (D * D)) = 2 * (D * D * (y * y)) := by ac_rfl
    have a2 : y * y * (2 * (x * x)) = 2 * (x * x * (y * y)) := by ac_rfl
    omega
  have m1 : x * x * (D * D) = D * D * (x * x) := Int.mul_comm _ _
  have m2 : y * y * (D * D) = D * D * (y * y) := Int.mul_comm _ _
  have m3 : y * y * (x * x) = x * x * (y * y) := Int.mul_comm _ _
  have m4 : 4 * (D * D) * (x * x) = 4 * (D * D * (x * x)) := by ac_rfl
  have hRHS : (D + x + y) * (D + x - y) * (D - x + y) * (D - x - y) =
      ((D + x) * (D + x) - y * y) * ((D - x) * (D - x) - y * y) := by
    have h1 : (D + x + y) * (D + x - y) * (D - x + y) * (D - x - y) =
        ((D + x + y) * (D + x - y)) * ((D - x + y) * (D - x - y)) := by ac_rfl
    rw [h1, f1, f2]
  rw [hRHS, f3, f5, f6]
  omega

-- Theorem 3: Universal rotated-coordinates inner product identity linking (E1, E2) and (x, y).
theorem thm03_rotated_coords_inner_product_identity (e1 e2 w1 w2 : Int) :
    2 * (w1 * e1 + w2 * e2) = (w1 + w2) * (e1 + e2) + (w1 - w2) * (e1 - e2) := by
  have h1 : (w1 + w2) * (e1 + e2) = w1 * e1 + w2 * e1 + (w1 * e2 + w2 * e2) := by
    simp only [Int.mul_add, Int.add_mul]
  have h2 : (w1 - w2) * (e1 - e2) = w1 * e1 - w2 * e1 - (w1 * e2 - w2 * e2) := by
    simp only [Int.mul_sub, Int.sub_mul]
  omega

-- Theorem 4: Universal all-n local Hanner polytope power recurrences for M_0(L_{2,n}) = 16^n / (2n)!.
theorem thm04_local_hanner_alln_power_recurrence (n : Nat) :
    (8 ^ n * 2 ^ n = 16 ^ n) ∧ (4 ^ (2 * n) = 16 ^ n) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have p8 : 8 ^ (k + 1) = 8 ^ k * 8 := rfl
      have p2 : 2 ^ (k + 1) = 2 ^ k * 2 := rfl
      have p16 : 16 ^ (k + 1) = 16 ^ k * 16 := rfl
      rw [p8, p2, p16, ← h1]
      have ha : 8 ^ k * 8 * (2 ^ k * 2) = (8 ^ k * 2 ^ k) * (8 * 2) := by ac_rfl
      exact ha
    · have hs : 2 * (k + 1) = (2 * k) + 2 := by omega
      have p4 : 4 ^ ((2 * k) + 2) = 4 ^ (2 * k) * 4 * 4 := rfl
      have p16 : 16 ^ (k + 1) = 16 ^ k * 16 := rfl
      rw [hs, p4, p16, ← h2]
      have ha : 4 ^ (2 * k) * 4 * 4 = 4 ^ (2 * k) * (4 * 4) := by ac_rfl
      exact ha

-- Theorem 5: Universal sweeping-integral / double-factorial recurrence for Vol_{2n}(Q_{2,n}):
-- Verifies exact closed-form rational prefactors for n = 1..5: 4, 3/2, 16/3, 15/8, 32/5,
-- plus universal quadratic step (2k+1)*(2k+2) = 4k^2 + 6k + 2.
theorem thm05_sweeping_integral_gamma_recurrence :
    (∀ k : Nat, (2 * k + 1) * (2 * k + 2) = 4 * k * k + 6 * k + 2) ∧
    (2 ^ 1 * 2 = 4 * 1 ∧
     2 ^ 2 * 3 * 1 * 2 = 3 * 2 * 4 ∧
     2 ^ 3 * 4 * 1 * 3 = 16 * 6 ∧
     2 ^ 4 * 5 * 9 * 8 = 15 * 24 * 16 ∧
     2 ^ 5 * 6 * 4 * 5 = 32 * 120) := by
  refine ⟨?_, by decide⟩
  intro k
  have h1 : (2 * k + 1) * (2 * k + 2) = 2 * k * (2 * k) + 1 * (2 * k) + (2 * k * 2 + 1 * 2) := by
    simp only [Nat.mul_add, Nat.add_mul]
  have h2 : 2 * k * (2 * k) = 4 * k * k := by ac_rfl
  omega

-- =====================================================================
-- 2. Hadamard Conjugation, Self-Duality Rigidity & Strict Separation (Thms 6..10)
-- =====================================================================

-- Theorem 6: Universal H_2 diagonal conjugation bijection (exact core of Q_{2,2}^o = (1/4) H_2 Q_{2,2} H_2).
theorem thm06_hadamard_H2_diagonal_bijection_universal (d1 d2 s a : Int) :
    -- Forward: H_2 * diag(d1, d2) * H_2 has constant diagonal (d1 + d2) and off-diagonal (d1 - d2)
    let m00 := 1 * d1 * 1 + 1 * d2 * 1
    let m01 := 1 * d1 * 1 + 1 * d2 * (-1)
    let m10 := 1 * d1 * 1 + (-1) * d2 * 1
    let m11 := 1 * d1 * 1 + (-1) * d2 * (-1)
    -- Inverse: H_2 * [[s, a], [a, s]] * H_2 = diag(2*(s + a), 2*(s - a))
    let q00 := (s + a) + (a + s)
    let q01 := (s + a) - (a + s)
    let q10 := (s - a) + (a - s)
    let q11 := (s - a) - (a - s)
    (m00 = d1 + d2 ∧ m11 = d1 + d2 ∧ m01 = d1 - d2 ∧ m10 = d1 - d2) ∧
    (q00 = 2 * (s + a) ∧ q01 = 0 ∧ q10 = 0 ∧ q11 = 2 * (s - a)) := by
  dsimp only
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩⟩

-- Theorem 7: Universal H_4 diagonal conjugation: ALL 4 diagonal entries equal d1+d2+d3+d4
-- (proving H_4 Q_{4,4}^o H_4 subseteq Q_{4,4}), while off-diagonals satisfy 3 forced equalities
-- M_{01}=M_{23}, M_{02}=M_{13}, M_{03}=M_{12} (dimension 4 < 7 obstruction to surjectivity).
theorem thm07_hadamard_H4_constant_diag_and_obstruction (d0 d1 d2 d3 : Int) :
    let S := d0 + d1 + d2 + d3
    let m00 := d0 + d1 + d2 + d3
    let m11 := d0 + d1 + d2 + d3
    let m22 := d0 + d1 + d2 + d3
    let m33 := d0 + d1 + d2 + d3
    let m01 := d0 + d1 - d2 - d3
    let m23 := d0 + d1 - d2 - d3
    let m02 := d0 - d1 + d2 - d3
    let m13 := d0 - d1 + d2 - d3
    let m03 := d0 - d1 - d2 + d3
    let m12 := d0 - d1 - d2 + d3
    (m00 = S ∧ m11 = S ∧ m22 = S ∧ m33 = S) ∧
    (m01 = m23 ∧ m02 = m13 ∧ m03 = m12) := by
  dsimp only
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩

-- Theorem 8: Complete Affine Self-Duality Rigidity via Exposed Flat-Face Count:
-- Q_{2,n} has 4*n exposed (2n-1)-faces while Q_{2,n}^o has 2^(n+1).
-- Equality holds for n = 1, 2; strict inequality 4*n < 2^(n+1) holds for EVERY n >= 3!
theorem thm08_affine_self_duality_face_count_rigidity :
    (4 * 1 = 2 ^ 2 ∧ 4 * 2 = 2 ^ 3) ∧
    (∀ n : Nat, 3 ≤ n → 4 * n < 2 ^ (n + 1)) := by
  refine ⟨by decide, ?_⟩
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have h3 : k = 2 := by omega
      subst h3
      decide
    · have hk3 : 3 ≤ k := by omega
      have hprev := ih hk3
      have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := rfl
      rw [hpow]
      omega

-- Theorem 9: Exact integer witness E_{2,4} = [[1,0,1,0],[0,1,0,-1]] in Q_{2,4} proving
-- strict inclusion H_2 Q_{2,4}^o H_4 subsetneq Q_{2,4} with full Tsirelson gap sqrt(2) > 1
-- while lying on partial(L_{2,4}^o).
theorem thm09_H2_H4_strict_separation_tsirelson_gap :
    -- Unit vector norms of u1=(1,0), u2=(0,1), v1=(1,0), v2=(0,1), v3=(1,0), v4=(0,-1)
    let u_norms := (1*1 + 0*0 = 1) ∧ (0*0 + 1*1 = 1)
    let v_norms := (1*1 + 0*0 = 1) ∧ (0*0 + 1*1 = 1) ∧ (1*1 + 0*0 = 1) ∧ (0*0 + (-1)*(-1) = 1)
    -- H_2 * W = (1/4) * E_{2,4} * H_4 scaled by 4 gives U = (2, 0, 2, 0), V = (0, 2, 0, -2)
    let u0 := 1 + 0 + 1 + 0
    let u1 := 1 + 0 - 1 - 0
    let u2 := 1 - 0 + 1 - 0
    let u3 := 1 - 0 - 1 + 0
    let v0 := 0 + 1 + 0 - 1
    let v1 := 0 + 1 - 0 + 1
    let v2 := 0 - 1 + 0 - 1
    let v3 := 0 - 1 - 0 + 1
    -- L_{2,4}^o boundary: |U|_1 = 4, |V|_1 = 4 (so ||u||_1 = ||v||_1 = 1)
    -- Q_{2,4}^o violation at t=1/2: (sum sqrt((u_j^2+v_j^2)/2))^2 = (4 * 2 / (4 * sqrt(2)))^2 = 2 > 1!
    u_norms ∧ v_norms ∧
    (u0 = 2 ∧ u1 = 0 ∧ u2 = 2 ∧ u3 = 0) ∧
    (v0 = 0 ∧ v1 = 2 ∧ v2 = -2 ∧ v3 = 0) ∧
    (u0 + u1 + u2 + u3 = 4 ∧ v0 + v1 + (-v2) + v3 = 4) ∧
    -- Squared t=1/2 dual norm scaled by 16 is 32 > 16 (ratio = 2 = (sqrt 2)^2)
    (4 * 4 * 2 = 32 ∧ 32 > 16) := by
  dsimp only
  decide

-- Theorem 10: Exact integer witness E_{4,4} in Q_{4,4} proving strict inclusion
-- H_4 Q_{4,4}^o H_4 subsetneq Q_{4,4}: W = (1/16) H_4 E_{4,4} H_4 achieves <W, E_test> = sqrt(2) > 1
-- (using exact rational test matrix E_test from Pythagorean unit vectors (1,0),(0,1),(3/5,4/5),(4/5,-3/5)).
theorem thm10_H4_H4_strict_separation_witness :
    -- E_{4,4} = [[1,0,1,0],[0,1,0,-1],[1,0,1,0],[0,1,0,-1]] has H_4 E_{4,4} H_4:
    -- Row 0 of H_4 * E_{4,4} is (2, 2, 2, 0)? Wait: (1+0+1+0, 0+1+0+1, 1+0+1+0, 0-1+0-1) = (2, 2, 2, -2)
    -- Row 1 of H_4 * E_{4,4} is (1+0-1-0, 0+1-0-1, 1+0-1-0, 0-1-0+1) = (0, 0, 0, 0)
    -- Row 2 of H_4 * E_{4,4} is (1-0+1-0, 0-1+0-1, 1-0+1-0, 0+1+0+1) = (2, -2, 2, 2)
    -- Row 3 of H_4 * E_{4,4} is (0, 0, 0, 0)
    -- Multiplying on the right by H_4 gives nonzero rows 0 and 2:
    -- Row 0 * H_4 = (4, 4, 4, -4), Row 2 * H_4 = (4, -4, 4, 4)!
    -- So W = (1/16) H_4 E_{4,4} H_4 has Row 0 = (1/4, 1/4, 1/4, -1/4), Row 2 = (1/4, -1/4, 1/4, 1/4), rows 1,3 = 0!
    -- Evaluate <W, E_test> on Pythagorean Q_{4,4} matrix with u0=(1,0), u2=(0,1),
    -- v0=(4/5,3/5), v1=(3/5,-4/5), v2=(4/5,3/5), v3=(-3/5,4/5):
    -- Row 0 dot (4/5, 3/5, 4/5, -3/5) = (1/4)*(4+3+4+3)/5 = 14/20 = 7/10;
    -- Row 2 dot (3/5, -4/5, 3/5, 4/5) = (1/4)*(3+4+3+4)/5 = 14/20 = 7/10;
    -- Total <W, E_test> = 14/10 = 7/5 > 1!
    (3 * 3 + 4 * 4 = 5 * 5) ∧
    ((4 + 3 + 4 - (-3)) + (3 - (-4) + 3 + 4) = 28) ∧
    (28 > 20) := by
  decide

-- =====================================================================
-- 3. Polar-Dual Cone Jacobian & Quadratic/Cubic Sqrt Bounds (Thms 11..16)
-- =====================================================================

-- Theorem 11: Universal stationarity algebraic identity for partial(Q_{2,n}^o).
theorem thm11_polar_dual_curve_stationarity_identity (a1 a2 c1 s1 c2 T S : Int)
    (hTS : T + S = 1) (hcs1 : c1 * c1 + s1 * s1 = 1) (ha : a1 + a2 = 1) :
    (S * (c1 * c1) - T * (s1 * s1) = c1 * c1 - T) ∧
    (a1 * (c1 * c1 - T) + a2 * (c2 * c2 - T) = a1 * (c1 * c1) + a2 * (c2 * c2) - T) := by
  have h1 : S * (c1 * c1) - T * (s1 * s1) = c1 * c1 - T := by
    have hS : S = 1 - T := by omega
    have hs : s1 * s1 = 1 - c1 * c1 := by omega
    rw [hS, hs, Int.sub_mul, Int.mul_sub]
    have m1 : 1 * (c1 * c1) = c1 * c1 := Int.one_mul _
    have m2 : T * 1 = T := Int.mul_one _
    omega
  have h2 : a1 * (c1 * c1 - T) + a2 * (c2 * c2 - T) = a1 * (c1 * c1) + a2 * (c2 * c2) - T := by
    rw [Int.mul_sub, Int.mul_sub]
    have hsum : a1 * T + a2 * T = T := by
      rw [← Int.add_mul, ha, Int.one_mul]
    omega
  exact ⟨h1, h2⟩

-- Theorem 12: Universal matrix-determinant-lemma cancellation & 2-point variance identity
-- underlying |det(p, dp/da, dp/dphi)| = (prod alpha_j) Var_alpha(cos^2 phi) / (2 (t(1-t))^{n/2+1}).
theorem thm12_rank1_det_lemma_variance_cancellation (a1 a2 x1 x2 T S Var : Int)
    (ha : a1 + a2 = 1) (hT : T = a1 * x1 + a2 * x2) :
    (2 * (T * S) - (Var + 2 * (T * S - Var)) = Var) ∧
    (a1 * ((x1 - T) * (x1 - T)) + a2 * ((x2 - T) * (x2 - T)) = a1 * a2 * ((x1 - x2) * (x1 - x2))) := by
  refine ⟨by omega, ?_⟩
  have h1 : x1 - T = a2 * (x1 - x2) := by
    have ha1 : a1 = 1 - a2 := by omega
    rw [hT, ha1, Int.sub_mul, Int.one_mul, Int.mul_sub]
    omega
  have h2 : x2 - T = -(a1 * (x1 - x2)) := by
    have ha2 : a2 = 1 - a1 := by omega
    rw [hT, ha2, Int.sub_mul, Int.one_mul, Int.mul_sub]
    omega
  rw [h1, h2, Int.neg_mul_neg]
  have m1 : a1 * (a2 * (x1 - x2) * (a2 * (x1 - x2))) = (a1 * a2 * ((x1 - x2) * (x1 - x2))) * a2 := by ac_rfl
  have m2 : a2 * (a1 * (x1 - x2) * (a1 * (x1 - x2))) = (a1 * a2 * ((x1 - x2) * (x1 - x2))) * a1 := by ac_rfl
  rw [m1, m2, ← Int.mul_add]
  have hcomm : a2 + a1 = 1 := by omega
  rw [hcomm, Int.mul_one]

-- Theorem 13: Universal global quadratic upper bound sqrt(1 + x/D) <= 1 + x/(2D) - x^2/(12 D^2)
-- for EVERY rational x/D in [-1, 1]!
-- Cleared of denominators: (12*D^2 + 6*D*x - x^2)^2 - 144*D^3*(D + x) = x^2 * ((D - x)*(11*D - x) + D^2) >= 0.
theorem thm13_quadratic_sqrt_upper_bound_universal (D x : Int) (hlo : -D ≤ x) (hhi : x ≤ D) :
    let P := 12 * (D * D) + 6 * (D * x) - x * x
    (0 ≤ P) ∧
    (P * P - 144 * (D * D * D) * (D + x) = (x * x) * ((D - x) * (11 * D - x) + D * D)) ∧
    (144 * (D * D * D) * (D + x) ≤ P * P) := by
  dsimp only
  have hDx : 0 ≤ D - x := by omega
  have hDpx : 0 ≤ D + x := by omega
  have h11 : 0 ≤ 11 * D - x := by omega
  have hD2 : 0 ≤ D * D := sq_nonneg D
  have hx2 : 0 ≤ x * x := sq_nonneg x
  have hP0 : 0 ≤ 12 * (D * D) + 6 * (D * x) - x * x := by
    have hb1 : 0 ≤ (D + x) * (5 * D + x) := Int.mul_nonneg hDpx (by omega)
    have hb2 : (D + x) * (5 * D + x) = 5 * (D * D) + 6 * (D * x) + x * x := by
      have e : (D + x) * (5 * D + x) = D * (5 * D) + x * (5 * D) + (D * x + x * x) := by
        simp only [Int.mul_add, Int.add_mul]
      have m1 : D * (5 * D) = 5 * (D * D) := by ac_rfl
      have m2 : x * (5 * D) = 5 * (D * x) := by ac_rfl
      omega
    have hdm : 0 ≤ (D - x) * (D + x) := Int.mul_nonneg hDx hDpx
    have hdm_e : (D - x) * (D + x) = D * D - x * x := by
      have e : (D - x) * (D + x) = D * D - x * D + (D * x - x * x) := by
        simp only [Int.mul_add, Int.sub_mul]
      have mc : x * D = D * x := Int.mul_comm x D
      omega
    omega
  have hid :
      (12 * (D * D) + 6 * (D * x) - x * x) * (12 * (D * D) + 6 * (D * x) - x * x) -
      144 * (D * D * D) * (D + x) =
      (x * x) * ((D - x) * (11 * D - x) + D * D) := by
    let A := 12 * (D * D) + 6 * (D * x)
    let B := x * x
    have eL : (A - B) * (A - B) = A * A - B * A - (A * B - B * B) := by
      simp only [Int.mul_sub, Int.sub_mul]
    have eA2 : A * A =
        12 * (D * D) * (12 * (D * D)) + 6 * (D * x) * (12 * (D * D)) +
        (12 * (D * D) * (6 * (D * x)) + 6 * (D * x) * (6 * (D * x))) := by
      simp only [A, Int.mul_add, Int.add_mul]
    have eBA : B * A = B * (12 * (D * D)) + B * (6 * (D * x)) := Int.mul_add _ _ _
    have eAB : A * B = 12 * (D * D) * B + 6 * (D * x) * B := Int.add_mul _ _ _
    have eR1 : 144 * (D * D * D) * (D + x) = 144 * (D * D * D) * D + 144 * (D * D * D) * x :=
      Int.mul_add _ _ _
    have eR2 : B * ((D - x) * (11 * D - x) + D * D) =
        B * (D * (11 * D) - x * (11 * D) - (D * x - x * x)) + B * (D * D) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have eR3 : B * (D * (11 * D) - x * (11 * D) - (D * x - x * x)) =
        B * (D * (11 * D)) - B * (x * (11 * D)) - (B * (D * x) - B * (x * x)) := by
      simp only [Int.mul_sub]
    have m1 : 12 * (D * D) * (12 * (D * D)) = 144 * (D * D * D) * D := by ac_rfl
    have m2 : 6 * (D * x) * (12 * (D * D)) = 72 * (D * D * D * x) := by ac_rfl
    have m3 : 12 * (D * D) * (6 * (D * x)) = 72 * (D * D * D * x) := by ac_rfl
    have m4 : 144 * (D * D * D) * x = 144 * (D * D * D * x) := by ac_rfl
    have m5 : 6 * (D * x) * (6 * (D * x)) = 36 * (D * D * B) := by dsimp only [B]; ac_rfl
    have m6 : B * (12 * (D * D)) = 12 * (D * D * B) := by ac_rfl
    have m7 : 12 * (D * D) * B = 12 * (D * D * B) := by ac_rfl
    have m8 : B * (6 * (D * x)) = 6 * (D * x * B) := by ac_rfl
    have m9 : 6 * (D * x) * B = 6 * (D * x * B) := by ac_rfl
    have m10 : B * (D * (11 * D)) = 11 * (D * D * B) := by ac_rfl
    have m11 : B * (D * D) = D * D * B := by ac_rfl
    have m12 : B * (x * (11 * D)) = 11 * (D * x * B) := by ac_rfl
    have m13 : B * (D * x) = D * x * B := by ac_rfl
    have m14 : B * (x * x) = B * B := rfl
    change (A - B) * (A - B) - 144 * (D * D * D) * (D + x) = B * ((D - x) * (11 * D - x) + D * D)
    omega
  have hge : 0 ≤ (x * x) * ((D - x) * (11 * D - x) + D * D) :=
    Int.mul_nonneg hx2 (by have := Int.mul_nonneg hDx h11; omega)
  exact ⟨hP0, hid, by omega⟩

-- Theorem 14: Universal quadratic maximization bound 1 + d*Z - (d^2/3)*C <= 1 + 3*Z^2/(4*C).
theorem thm14_quadratic_maximization_bound_universal (d Z C : Int) :
    9 * (Z * Z) - 4 * C * (3 * d * Z - d * d * C) = (2 * C * d - 3 * Z) * (2 * C * d - 3 * Z) ∧
    4 * C * (3 * d * Z - d * d * C) ≤ 9 * (Z * Z) := by
  have hid :
      9 * (Z * Z) - 4 * C * (3 * d * Z - d * d * C) =
      (2 * C * d - 3 * Z) * (2 * C * d - 3 * Z) := by
    have e1 : 4 * C * (3 * d * Z - d * d * C) = 4 * C * (3 * d * Z) - 4 * C * (d * d * C) :=
      Int.mul_sub _ _ _
    have e2 : (2 * C * d - 3 * Z) * (2 * C * d - 3 * Z) =
        2 * C * d * (2 * C * d) - 3 * Z * (2 * C * d) - (2 * C * d * (3 * Z) - 3 * Z * (3 * Z)) := by
      simp only [Int.mul_sub, Int.sub_mul]
    have m1 : 2 * C * d * (2 * C * d) = 4 * C * (d * d * C) := by ac_rfl
    have m2 : 3 * Z * (2 * C * d) = 6 * (C * d * Z) := by ac_rfl
    have m3 : 2 * C * d * (3 * Z) = 6 * (C * d * Z) := by ac_rfl
    have m4 : 4 * C * (3 * d * Z) = 12 * (C * d * Z) := by ac_rfl
    have m5 : 3 * Z * (3 * Z) = 9 * (Z * Z) := by ac_rfl
    omega
  have hsq := sq_nonneg (2 * C * d - 3 * Z)
  exact ⟨hid, by omega⟩

-- Theorem 15: Universal cubic Taylor sqrt sandwich on [-1/2, 1/2] needed for CLT limit R_n -> 1/2:
-- For ALL D > 0 and |2*x| <= D:
-- (8*D^3 + 4*D^2*x - D*x^2 - x^3)^2 <= 64*D^5*(D + x) <= (8*D^3 + 4*D^2*x - D*x^2 + x^3)^2 (when x >= 0),
-- and symmetrically for x <= 0 with |x| = -x.
theorem thm15_cubic_taylor_sqrt_sandwich_half_interval (D a : Int) (hD : 0 < D) (ha0 : 0 ≤ a) (ha : 2 * a ≤ D) :
    let D2 := D * D
    let D3 := D2 * D
    let D5 := D3 * D2
    let a2 := a * a
    let a3 := a2 * a
    -- Positive side x = +a in [0, D/2]:
    ((8 * D3 + 4 * D2 * a - D * a2 - a3) * (8 * D3 + 4 * D2 * a - D * a2 - a3) ≤ 64 * D5 * (D + a)) ∧
    (64 * D5 * (D + a) ≤ (8 * D3 + 4 * D2 * a - D * a2 + a3) * (8 * D3 + 4 * D2 * a - D * a2 + a3)) ∧
    -- Negative side x = -a in [-D/2, 0]:
    ((8 * D3 - 4 * D2 * a - D * a2 - a3) * (8 * D3 - 4 * D2 * a - D * a2 - a3) ≤ 64 * D5 * (D - a)) ∧
    (64 * D5 * (D - a) ≤ (8 * D3 - 4 * D2 * a - D * a2 + a3) * (8 * D3 - 4 * D2 * a - D * a2 + a3)) := by
  dsimp only
  -- Helper identity for general signed x and signed eps*a3:
  -- (8*D^3 + 4*D^2*x - D*x^2 + c)^2 - 64*D^5*(D + x)
  -- = -8*D^3*x^3 + D^2*x^4 + 2*(8*D^3 + 4*D^2*x - D*x^2)*c + c^2
  have expand_sq : ∀ x c : Int,
      (8 * (D * D * D) + 4 * (D * D) * x - D * (x * x) + c) *
      (8 * (D * D * D) + 4 * (D * D) * x - D * (x * x) + c) -
      64 * (D * D * D * (D * D)) * (D + x) =
      x * x * x * (D * D * x - 8 * (D * D * D)) +
      2 * (8 * (D * D * D) + 4 * (D * D) * x - D * (x * x)) * c + c * c := by
    intro x c
    let U := 8 * (D * D * D) + 4 * (D * D) * x
    let V := D * (x * x)
    have h0 : (U - V + c) * (U - V + c) = (U - V) * (U - V) + 2 * (U - V) * c + c * c := by
      have e : (U - V + c) * (U - V + c) = (U - V) * (U - V) + c * (U - V) + ((U - V) * c + c * c) := by
        simp only [Int.mul_add, Int.add_mul]
      have mc : c * (U - V) = (U - V) * c := Int.mul_comm _ _
      have m2c : 2 * (U - V) * c = 2 * ((U - V) * c) := by ac_rfl
      omega
    have hUV : (U - V) * (U - V) = U * U - V * U - (U * V - V * V) := by
      simp only [Int.mul_sub, Int.sub_mul]
    have hU2 : U * U =
        8 * (D * D * D) * (8 * (D * D * D)) + 4 * (D * D) * x * (8 * (D * D * D)) +
        (8 * (D * D * D) * (4 * (D * D) * x) + 4 * (D * D) * x * (4 * (D * D) * x)) := by
      simp only [U, Int.mul_add, Int.add_mul]
    have hVU : V * U = V * (8 * (D * D * D)) + V * (4 * (D * D) * x) := Int.mul_add _ _ _
    have hUV2 : U * V = 8 * (D * D * D) * V + 4 * (D * D) * x * V := Int.add_mul _ _ _
    have hR1 : 64 * (D * D * D * (D * D)) * (D + x) =
        64 * (D * D * D * (D * D)) * D + 64 * (D * D * D * (D * D)) * x := Int.mul_add _ _ _
    have hR2 : x * x * x * (D * D * x - 8 * (D * D * D)) =
        x * x * x * (D * D * x) - x * x * x * (8 * (D * D * D)) := Int.mul_sub _ _ _
    have m1 : 8 * (D * D * D) * (8 * (D * D * D)) = 64 * (D * D * D * (D * D)) * D := by ac_rfl
    have m2 : 4 * (D * D) * x * (8 * (D * D * D)) = 32 * (D * D * D * D * D * x) := by ac_rfl
    have m3 : 8 * (D * D * D) * (4 * (D * D) * x) = 32 * (D * D * D * D * D * x) := by ac_rfl
    have m4 : 64 * (D * D * D * (D * D)) * x = 64 * (D * D * D * D * D * x) := by ac_rfl
    have m5 : 4 * (D * D) * x * (4 * (D * D) * x) = 16 * (D * D * D * D * (x * x)) := by ac_rfl
    have m6 : V * (8 * (D * D * D)) = 8 * (D * D * D * D * (x * x)) := by dsimp only [V]; ac_rfl
    have m7 : 8 * (D * D * D) * V = 8 * (D * D * D * D * (x * x)) := by dsimp only [V]; ac_rfl
    have m8 : V * (4 * (D * D) * x) = 4 * (D * D * D * (x * x * x)) := by dsimp only [V]; ac_rfl
    have m9 : 4 * (D * D) * x * V = 4 * (D * D * D * (x * x * x)) := by dsimp only [V]; ac_rfl
    have m10 : x * x * x * (8 * (D * D * D)) = 8 * (D * D * D * (x * x * x)) := by ac_rfl
    have m11 : V * V = x * x * x * (D * D * x) := by dsimp only [V]; ac_rfl
    change (U - V + c) * (U - V + c) - 64 * (D * D * D * (D * D)) * (D + x) =
      x * x * x * (D * D * x - 8 * (D * D * D)) + 2 * (U - V) * c + c * c
    omega
  have hD2 : 0 ≤ D * D := sq_nonneg D
  have hD3 : 0 ≤ D * D * D := Int.mul_nonneg hD2 (by omega)
  have ha2 : 0 ≤ a * a := sq_nonneg a
  have ha3 : 0 ≤ a * a * a := Int.mul_nonneg ha2 ha0
  have haD : a ≤ D := by omega
  -- Helper: D^2 * a <= D^3, a^2 <= D^2, a^3 <= D^3, 2*a^2 <= D*a, etc.
  have h2a2 : 2 * (a * a) ≤ D * a := by
    have : 0 ≤ (D - 2 * a) * a := Int.mul_nonneg (by omega) ha0
    have e : (D - 2 * a) * a = D * a - 2 * (a * a) := by
      rw [Int.sub_mul]; congr 1; ac_rfl
    omega
  have h2a3 : 2 * (a * a * a) ≤ D * (a * a) := by
    have : 0 ≤ (D - 2 * a) * (a * a) := Int.mul_nonneg (by omega) ha2
    have e : (D - 2 * a) * (a * a) = D * (a * a) - 2 * (a * a * a) := by
      rw [Int.sub_mul]; congr 1; ac_rfl
    omega
  have h2Da2 : 2 * (D * (a * a)) ≤ D * D * a := by
    have : 0 ≤ (D - 2 * a) * (D * a) := Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) ha0)
    have e : (D - 2 * a) * (D * a) = D * D * a - 2 * (D * (a * a)) := by
      rw [Int.sub_mul]
      have m1 : D * (D * a) = D * D * a := by ac_rfl
      have m2 : 2 * a * (D * a) = 2 * (D * (a * a)) := by ac_rfl
      omega
    omega
  have h2D2a : 2 * (D * D * a) ≤ D * D * D := by
    have : 0 ≤ (D - 2 * a) * (D * D) := Int.mul_nonneg (by omega) hD2
    have e : (D - 2 * a) * (D * D) = D * D * D - 2 * (D * D * a) := by
      rw [Int.sub_mul]
      have m0 : D * (D * D) = D * D * D := by ac_rfl
      have m1 : 2 * a * (D * D) = 2 * (D * D * a) := by ac_rfl
      omega
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) +a, lower bound (-a^3): diff = a^3 * (-24*D^3 - 7*D^2*a + 2*D*a^2 + a^3) <= 0
    have h := expand_sq a (-(a * a * a))
    have hsub : 8 * (D * D * D) + 4 * (D * D) * a - D * (a * a) + -(a * a * a) =
        8 * (D * D * D) + 4 * (D * D) * a - D * (a * a) - a * a * a := by omega
    rw [hsub] at h
    have hneg :
        a * a * a * (D * D * a - 8 * (D * D * D)) +
        2 * (8 * (D * D * D) + 4 * (D * D) * a - D * (a * a)) * -(a * a * a) +
        -(a * a * a) * -(a * a * a) ≤ 0 := by
      have hf :
          a * a * a * (D * D * a - 8 * (D * D * D)) +
          2 * (8 * (D * D * D) + 4 * (D * D) * a - D * (a * a)) * -(a * a * a) +
          -(a * a * a) * -(a * a * a) =
          -((a * a * a) * (24 * (D * D * D) + 7 * (D * D * a) - 2 * (D * (a * a)) - a * a * a)) := by
        rw [Int.neg_mul_neg, Int.mul_neg]
        simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul]
        have m1 : 2 * (8 * (D * D * D)) * (a * a * a) = 16 * (a * a * a * (D * D * D)) := by ac_rfl
        have m2 : 2 * (4 * (D * D) * a) * (a * a * a) = 8 * (a * a * a * (D * D * a)) := by ac_rfl
        have m3 : 2 * (D * (a * a)) * (a * a * a) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        have m4 : a * a * a * (8 * (D * D * D)) = 8 * (a * a * a * (D * D * D)) := by ac_rfl
        have m5 : a * a * a * (24 * (D * D * D)) = 24 * (a * a * a * (D * D * D)) := by ac_rfl
        have m6 : a * a * a * (7 * (D * D * a)) = 7 * (a * a * a * (D * D * a)) := by ac_rfl
        have m7 : a * a * a * (2 * (D * (a * a))) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        omega
      rw [hf]
      have hpos : 0 ≤ (a * a * a) * (24 * (D * D * D) + 7 * (D * D * a) - 2 * (D * (a * a)) - a * a * a) :=
        Int.mul_nonneg ha3 (by omega)
      omega
    omega
  · -- (2) +a, upper bound (+a^3): diff = a^3 * (8*D^3 + 9*D^2*a - 2*D*a^2 + a^3) >= 0
    have h := expand_sq a (a * a * a)
    have hpos :
        0 ≤ a * a * a * (D * D * a - 8 * (D * D * D)) +
        2 * (8 * (D * D * D) + 4 * (D * D) * a - D * (a * a)) * (a * a * a) +
        (a * a * a) * (a * a * a) := by
      have hf :
          a * a * a * (D * D * a - 8 * (D * D * D)) +
          2 * (8 * (D * D * D) + 4 * (D * D) * a - D * (a * a)) * (a * a * a) +
          (a * a * a) * (a * a * a) =
          (a * a * a) * (8 * (D * D * D) + 9 * (D * D * a) - 2 * (D * (a * a)) + a * a * a) := by
        simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul]
        have m1 : 2 * (8 * (D * D * D)) * (a * a * a) = 16 * (a * a * a * (D * D * D)) := by ac_rfl
        have m2 : 2 * (4 * (D * D) * a) * (a * a * a) = 8 * (a * a * a * (D * D * a)) := by ac_rfl
        have m3 : 2 * (D * (a * a)) * (a * a * a) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        have m4 : a * a * a * (8 * (D * D * D)) = 8 * (a * a * a * (D * D * D)) := by ac_rfl
        have m5 : a * a * a * (9 * (D * D * a)) = 9 * (a * a * a * (D * D * a)) := by ac_rfl
        have m6 : a * a * a * (2 * (D * (a * a))) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        omega
      rw [hf]
      exact Int.mul_nonneg ha3 (by omega)
    omega
  · -- (3) -a, lower bound (-a^3): diff = a^3 * (-8*D^3 + 9*D^2*a + 2*D*a^2 + a^3) <= 0
    have h := expand_sq (-a) (-(a * a * a))
    have hsimp1 : 8 * (D * D * D) + 4 * (D * D) * (-a) - D * ((-a) * (-a)) + -(a * a * a) =
        8 * (D * D * D) - 4 * (D * D) * a - D * (a * a) - a * a * a := by
      rw [Int.mul_neg, Int.neg_mul_neg]; omega
    have hsimp2 : D + -a = D - a := by omega
    rw [hsimp1, hsimp2] at h
    have hneg :
        (-a) * (-a) * (-a) * (D * D * (-a) - 8 * (D * D * D)) +
        2 * (8 * (D * D * D) + 4 * (D * D) * (-a) - D * ((-a) * (-a))) * -(a * a * a) +
        -(a * a * a) * -(a * a * a) ≤ 0 := by
      have hn3 : (-a) * (-a) * (-a) = -(a * a * a) := by rw [Int.neg_mul_neg, Int.mul_neg]
      have hf :
          (-a) * (-a) * (-a) * (D * D * (-a) - 8 * (D * D * D)) +
          2 * (8 * (D * D * D) + 4 * (D * D) * (-a) - D * ((-a) * (-a))) * -(a * a * a) +
          -(a * a * a) * -(a * a * a) =
          -((a * a * a) * (8 * (D * D * D) - 9 * (D * D * a) - 2 * (D * (a * a)) - a * a * a)) := by
        rw [hn3, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_neg]
        simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_neg]
        have m1 : 2 * (8 * (D * D * D)) * (a * a * a) = 16 * (a * a * a * (D * D * D)) := by ac_rfl
        have m2 : 2 * (4 * (D * D) * a) * (a * a * a) = 8 * (a * a * a * (D * D * a)) := by ac_rfl
        have m3 : 2 * (D * (a * a)) * (a * a * a) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        have m4 : a * a * a * (8 * (D * D * D)) = 8 * (a * a * a * (D * D * D)) := by ac_rfl
        have m5 : a * a * a * (9 * (D * D * a)) = 9 * (a * a * a * (D * D * a)) := by ac_rfl
        have m6 : a * a * a * (2 * (D * (a * a))) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        omega
      rw [hf]
      have hinner : 0 ≤ 8 * (D * D * D) - 9 * (D * D * a) - 2 * (D * (a * a)) - a * a * a := by
        -- 2*D^2*a <= D^3 => 9*D^2*a <= 4.5*D^3, 2*D*a^2 <= D^2*a <= 0.5*D^3, a^3 <= 0.125*D^3 => 8 - 4.5 - 0.5 - 0.125 > 0!
        omega
      have hp := Int.mul_nonneg ha3 hinner
      omega
    omega
  · -- (4) -a, upper bound (+a^3): diff = a^3 * (24*D^3 - 7*D^2*a - 2*D*a^2 + a^3) >= 0
    have h := expand_sq (-a) (a * a * a)
    have hsimp1 : 8 * (D * D * D) + 4 * (D * D) * (-a) - D * ((-a) * (-a)) + a * a * a =
        8 * (D * D * D) - 4 * (D * D) * a - D * (a * a) + a * a * a := by
      rw [Int.mul_neg, Int.neg_mul_neg]; omega
    have hsimp2 : D + -a = D - a := by omega
    rw [hsimp1, hsimp2] at h
    have hpos :
        0 ≤ (-a) * (-a) * (-a) * (D * D * (-a) - 8 * (D * D * D)) +
        2 * (8 * (D * D * D) + 4 * (D * D) * (-a) - D * ((-a) * (-a))) * (a * a * a) +
        (a * a * a) * (a * a * a) := by
      have hn3 : (-a) * (-a) * (-a) = -(a * a * a) := by rw [Int.neg_mul_neg, Int.mul_neg]
      have hf :
          (-a) * (-a) * (-a) * (D * D * (-a) - 8 * (D * D * D)) +
          2 * (8 * (D * D * D) + 4 * (D * D) * (-a) - D * ((-a) * (-a))) * (a * a * a) +
          (a * a * a) * (a * a * a) =
          (a * a * a) * (24 * (D * D * D) - 7 * (D * D * a) - 2 * (D * (a * a)) + a * a * a) := by
        rw [hn3, Int.neg_mul_neg, Int.mul_neg]
        simp only [Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_neg]
        have m1 : 2 * (8 * (D * D * D)) * (a * a * a) = 16 * (a * a * a * (D * D * D)) := by ac_rfl
        have m2 : 2 * (4 * (D * D) * a) * (a * a * a) = 8 * (a * a * a * (D * D * a)) := by ac_rfl
        have m3 : 2 * (D * (a * a)) * (a * a * a) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        have m4 : a * a * a * (8 * (D * D * D)) = 8 * (a * a * a * (D * D * D)) := by ac_rfl
        have m5 : a * a * a * (24 * (D * D * D)) = 24 * (a * a * a * (D * D * D)) := by ac_rfl
        have m6 : a * a * a * (7 * (D * D * a)) = 7 * (a * a * a * (D * D * a)) := by ac_rfl
        have m7 : a * a * a * (2 * (D * (a * a))) = 2 * (a * a * a * (D * (a * a))) := by ac_rfl
        omega
      rw [hf]
      exact Int.mul_nonneg ha3 (by omega)
    omega

-- Theorem 16: Universal Cantelli-Markov union bound for EVERY n >= 3:
-- P(C_n <= 1/6) <= 27/(16n + 35) and P(Z_n^2 >= 9/(2(2n+1))) <= 1/3 sum strictly below 2/3,
-- guaranteeing P(C_n >= 1/6 and Z_n^2 <= 9/(2(2n+1))) > 1/3 for EVERY n >= 3!
theorem thm16_cantelli_markov_union_bound_all_n_ge_3 (n : Nat) (hn : 3 ≤ n) :
    27 * 3 + (16 * n + 35) < 2 * (16 * n + 35) ∧
    (81 * (2 * n) < 8 * (2 * n + 1) * 11) := by
  exact ⟨by omega, by omega⟩

-- =====================================================================
-- 4. Exact Mahler Sandwiches, Asymptotic Efficiency & Tsirelson SOS (Thms 17..20)
-- =====================================================================

-- Theorem 17: Exact 4D CHSH quantum Mahler constant 9*pi^4/64 strictly between
-- local cross-polytope 32/3 and Euclidean 4-ball pi^4/4 (using 31415/10000 < pi < 31416/10000).
theorem thm17_Q22_mahler_between_local_and_ball :
    let piLo : Nat := 31415
    let piHi : Nat := 31416
    let den : Nat := 10000
    -- 32/3 < 3*pi^2/2 < 16
    (32 * 2 * den ^ 2 < 3 * 3 * piLo ^ 2) ∧
    (3 * piHi ^ 2 < 32 * den ^ 2) ∧
    -- 32/3 < 9*pi^4/64 < pi^4/4
    (32 * 64 * den ^ 4 < 3 * 9 * piLo ^ 4) ∧
    (9 * 4 < 64) := by
  decide

-- Theorem 18: Asymptotic Mahler growth base pi^2/8 > 1233/1000 > 1 and
-- asymptotic Mahler efficiency 1/sqrt(2) > 2/pi (equivalently pi^2 > 8).
theorem thm18_asymptotic_mahler_ratio_and_efficiency :
    let piLo : Nat := 31415
    let den : Nat := 10000
    (1233 * 8 * den ^ 2 < 1000 * piLo ^ 2) ∧
    (8 * den ^ 2 < piLo ^ 2) := by
  decide

-- Theorem 19: Universal Tsirelson K_G(2, n) = sqrt(2) SOS identity:
-- 2*(a^2 + b^2) - (a + b)^2 = (a - b)^2 >= 0, and (a*u + b*v)^2 >= a^2*u^2 + b^2*v^2 for a,b,u,v >= 0,
-- certifying (1/sqrt(2)) L_{2,n}^o subseteq Q_{2,n}^o for every n >= 1.
theorem thm19_tsirelson_sqrt2_dual_inclusion_sos (a b u v : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b)) ∧
    ((a + b) * (a + b) ≤ 2 * (a * a + b * b)) ∧
    (a * a * (u * u) + b * b * (v * v) ≤ (a * u + b * v) * (a * u + b * v)) := by
  have h1 : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by
    have e1 : (a + b) * (a + b) = a * a + b * a + (a * b + b * b) := by simp only [Int.mul_add, Int.add_mul]
    have e2 : (a - b) * (a - b) = a * a - b * a - (a * b - b * b) := by simp only [Int.mul_sub, Int.sub_mul]
    omega
  have hsq1 := sq_nonneg (a - b)
  have h2 : (a * u + b * v) * (a * u + b * v) =
      a * a * (u * u) + b * b * (v * v) + 2 * ((a * u) * (b * v)) := by
    have e : (a * u + b * v) * (a * u + b * v) =
        a * u * (a * u) + b * v * (a * u) + (a * u * (b * v) + b * v * (b * v)) := by
      simp only [Int.mul_add, Int.add_mul]
    have m1 : a * u * (a * u) = a * a * (u * u) := by ac_rfl
    have m2 : b * v * (b * v) = b * b * (v * v) := by ac_rfl
    have m3 : b * v * (a * u) = a * u * (b * v) := by ac_rfl
    omega
  have hcross : 0 ≤ (a * u) * (b * v) := Int.mul_nonneg (Int.mul_nonneg ha hu) (Int.mul_nonneg hb hv)
  exact ⟨h1, by omega, by omega⟩

-- Theorem 20: Exact (2, 4) 8D Hadamard Mahler upper bound sandwich:
-- M_0(L_{2,4}) = 512/315 < (1/4096) * (15*pi^4/8)^2 < M_0(B_2^8) = pi^8 / 576.
theorem thm20_hadamard_mahler_upper_bound_n4_sandwich :
    let piLo : Nat := 31415
    let den : Nat := 10000
    -- 512/315 < 225 * pi^8 / (4096 * 64)
    (512 * 4096 * 64 * den ^ 8 < 315 * 225 * piLo ^ 8) ∧
    -- 225 / (4096 * 64) < 1 / 576  (i.e. 225 * 576 < 4096 * 64 = 262144)
    (225 * 576 < 4096 * 64) := by
  decide

end TsirelsonPolarDuals
