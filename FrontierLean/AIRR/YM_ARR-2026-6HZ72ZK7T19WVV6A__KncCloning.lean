/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-6HZ72ZK7T19WVV6A/
  Paper: Entanglement Non-Increase, Monotonicity Failure, Universal Half-Ceiling, and Asymmetric Trade-Offs for the Karpov, Navez, and Cerf Cloner
  Source: papers/2026/12/6H/ARR-2026-6HZ72ZK7T19WVV6A/src/lean/KncCloning.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  KncCloning.lean — Pure Init-only Lean 4.36.0 formalization of all universal
  algebraic and polynomial certificates for the all-dimension resolution of
  Karpov, Navez, and Cerf (Phys. Rev. A 72, 042314, 2005).

  Zero Mathlib, zero sorry, zero admit, zero native_decide.
  All axioms strictly subset of {propext, Quot.sound}.
-/

namespace KncCloning

/-- Radicand polynomial R(d)^2 = d^6 + 2 d^4 - 15 d^2 + 16. -/
def radSq (d : Int) : Int :=
  d ^ 6 + 2 * d ^ 4 - 15 * d ^ 2 + 16

/-! ## Elementary power and positivity helpers over Int (no Classical.choice) -/

private theorem pow2 (x : Int) : x ^ 2 = x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem pow3 (x : Int) : x ^ 3 = x * x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem pow4 (x : Int) : x ^ 4 = x * x * x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem pow6 (x : Int) : x ^ 6 = x * x * x * x * x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem sq_nonneg_int (a : Int) : a * a ≥ 0 := by
  by_cases h : a ≥ 0
  · exact Int.mul_nonneg h h
  · have h' : -a ≥ 0 := by omega
    have heq : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
    rw [heq]
    exact Int.mul_nonneg h' h'

private theorem sq_nonneg (a : Int) : a ^ 2 ≥ 0 := by
  rw [pow2]; exact sq_nonneg_int a

private theorem sq_pos_of_pos {a : Int} (ha : a > 0) : a ^ 2 > 0 := by
  rw [pow2]; exact Int.mul_pos ha ha

private theorem d_sq_ge_four {d : Int} (hd : d ≥ 2) : d * d ≥ 4 := by
  have h1 : d - 2 ≥ 0 := by omega
  have h2 := sq_nonneg_int (d - 2)
  have heq : d * d = (d - 2) * (d - 2) + 4 * d - 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c2 : d * 2 = 2 * d := Int.mul_comm d 2
    rw [c2]; omega
  omega

private theorem d_sq_sub_one_pos {d : Int} (hd : d ≥ 2) : d ^ 2 - 1 > 0 := by
  rw [pow2]; have h := d_sq_ge_four hd; omega

private theorem d_sq_sub_two_pos {d : Int} (hd : d ≥ 2) : d ^ 2 - 2 > 0 := by
  rw [pow2]; have h := d_sq_ge_four hd; omega

/-! ## Helper polynomial expansions in one variable s : Int -/

private theorem sq_sub_const (s c : Int) : (s - c) * (s - c) = s * s - 2 * c * s + c * c := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcs : s * c = c * s := Int.mul_comm s c
  have h2 : 2 * c * s = c * s + c * s := by
    rw [Int.mul_assoc, Int.two_mul]
  rw [hcs, h2]; omega

private theorem sq_add_const (s c : Int) : (s + c) * (s + c) = s * s + 2 * c * s + c * c := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcs : s * c = c * s := Int.mul_comm s c
  have h2 : 2 * c * s = c * s + c * s := by
    rw [Int.mul_assoc, Int.two_mul]
  rw [hcs, h2]; omega

/-! ## Theorem Group 1: Radicand Decomposition and Universal Brackets (Theorem 1) -/

/-- Exact decomposition R(d)^2 = d^2 (d^2 - 1)^2 + 4 (d^2 - 2)^2 for all integers d. -/
theorem radicand_decomp (d : Int) :
    radSq d = d ^ 2 * (d ^ 2 - 1) ^ 2 + 4 * (d ^ 2 - 2) ^ 2 := by
  unfold radSq
  let s := d * d
  have h2 : d ^ 2 = s := pow2 d
  have h4 : d ^ 4 = s * s := by rw [pow4]; simp only [s, Int.mul_assoc]
  have h6 : d ^ 6 = s * s * s := by rw [pow6]; simp only [s, Int.mul_assoc]
  rw [h2, h4, h6, pow2 (s - 1), pow2 (s - 2), sq_sub_const s 1, sq_sub_const s 2]
  rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have a1 : s * (2 * 1 * s) = 2 * (s * s) := by
    rw [Int.mul_one, ← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc]
  have a2 : s * (s * s) = s * s * s := (Int.mul_assoc s s s).symm
  have a3 : s * (1 * 1) = s := by rw [Int.mul_one, Int.mul_one]
  rw [a1, a2, a3]
  omega

/-- Exact upper bracket (d^3 + d)^2 - R(d)^2 = 16 (d^2 - 1) > 0 for all d >= 2. -/
theorem radicand_upper_bracket (d : Int) (hd : d ≥ 2) :
    (d ^ 3 + d) ^ 2 - radSq d = 16 * (d ^ 2 - 1) ∧ 16 * (d ^ 2 - 1) > 0 := by
  refine ⟨?_, by have h := d_sq_sub_one_pos hd; omega⟩
  unfold radSq
  let s := d * d
  have h2 : d ^ 2 = s := pow2 d
  have h3 : d ^ 3 = s * d := pow3 d
  have h4 : d ^ 4 = s * s := by rw [pow4]; simp only [s, Int.mul_assoc]
  have h6 : d ^ 6 = s * s * s := by rw [pow6]; simp only [s, Int.mul_assoc]
  rw [pow2 (d ^ 3 + d), h3, h2, h4, h6]
  have f1 : s * d + d = (s + 1) * d := by rw [Int.add_mul, Int.one_mul]
  rw [f1]
  have f2 : ((s + 1) * d) * ((s + 1) * d) = (s + 1) * (s + 1) * s := by
    calc ((s + 1) * d) * ((s + 1) * d)
        = (s + 1) * (d * ((s + 1) * d)) := Int.mul_assoc _ _ _
      _ = (s + 1) * ((s + 1) * (d * d)) := by
            rw [← Int.mul_assoc d (s + 1) d, Int.mul_comm d (s + 1), Int.mul_assoc]
      _ = (s + 1) * (s + 1) * s := (Int.mul_assoc _ _ _).symm
  rw [f2, sq_add_const s 1]
  rw [Int.add_mul, Int.add_mul, Int.mul_one, Int.one_mul]
  have f3 : 2 * s * s = 2 * (s * s) := Int.mul_assoc 2 s s
  rw [f3]; omega

/-- Exact lower bracket R(d)^2 - (d^3 - d)^2 = 4 (d^2 - 2)^2 > 0 for all d >= 2. -/
theorem radicand_lower_bracket (d : Int) (hd : d ≥ 2) :
    radSq d - (d ^ 3 - d) ^ 2 = 4 * (d ^ 2 - 2) ^ 2 ∧ 4 * (d ^ 2 - 2) ^ 2 > 0 := by
  refine ⟨?_, by have h := sq_pos_of_pos (d_sq_sub_two_pos hd); omega⟩
  have h := radicand_decomp d
  have hmul : (d ^ 3 - d) ^ 2 = d ^ 2 * (d ^ 2 - 1) ^ 2 := by
    let s := d * d
    have h2 : d ^ 2 = s := pow2 d
    have h3 : d ^ 3 = s * d := pow3 d
    rw [pow2 (d ^ 3 - d), h3, h2, pow2 (s - 1)]
    have f1 : s * d - d = (s - 1) * d := by rw [Int.sub_mul, Int.one_mul]
    rw [f1]
    calc ((s - 1) * d) * ((s - 1) * d)
        = (s - 1) * (d * ((s - 1) * d)) := Int.mul_assoc _ _ _
      _ = (s - 1) * ((s - 1) * (d * d)) := by
            rw [← Int.mul_assoc d (s - 1) d, Int.mul_comm d (s - 1), Int.mul_assoc]
      _ = ((s - 1) * (s - 1)) * s := (Int.mul_assoc _ _ _).symm
      _ = s * ((s - 1) * (s - 1)) := Int.mul_comm _ _
  rw [h, hmul]; omega

/-! ## Theorem Group 2: Strict Negativity c_2(d) < 0 and Exact c_1(d) Identity (Theorem 1) -/

/-- Pure-integer algebraic identity in s = d^2 used for c_2(d) < 0. -/
private theorem c2_poly_in_s (s : Int) :
    let s2 := s * s
    let s3 := s2 * s
    (s3 - 2 * s2 - 3 * s + 8) * (s3 - 2 * s2 - 3 * s + 8)
      - s * ((s - 3) * (s - 3)) * (s3 + 2 * s2 - 15 * s + 16)
    = 16 * ((s - 1) * (s - 1)) * ((s - 2) * (s - 2)) := by
  intro s2 s3
  let s4 := s3 * s
  let s5 := s4 * s
  let s6 := s5 * s
  have h_s2s2 : s2 * s2 = s4 := by dsimp [s4, s3, s2]; rw [← Int.mul_assoc]
  have h_s3s2 : s3 * s2 = s5 := by dsimp [s5, s4, s3, s2]; simp only [Int.mul_assoc]
  have h_s2s3 : s2 * s3 = s5 := by dsimp [s5, s4, s3, s2]; simp only [Int.mul_assoc]
  have h_s3s3 : s3 * s3 = s6 := by dsimp [s6, s5, s4, s3, s2]; simp only [Int.mul_assoc]
  have h_ss2  : s * s2  = s3 := by dsimp [s3, s2]; rw [← Int.mul_assoc]
  have h_ss3  : s * s3  = s4 := by dsimp [s4, s3, s2]; simp only [Int.mul_assoc]
  have h_ss4  : s * s4  = s5 := by dsimp [s5, s4, s3, s2]; simp only [Int.mul_assoc]
  have h_ss5  : s * s5  = s6 := by dsimp [s6, s5, s4, s3, s2]; simp only [Int.mul_assoc]
  have h_s2s  : s2 * s  = s3 := rfl
  have h_s3s  : s3 * s  = s4 := rfl
  have h_s4s  : s4 * s  = s5 := rfl
  -- Expand P = (s3 - 2*s2 - 3*s + 8)^2 using A = s3 - 2*s2, B = 8 - 3*s
  have hP : (s3 - 2 * s2 - 3 * s + 8) * (s3 - 2 * s2 - 3 * s + 8)
      = s6 - 4 * s5 - 2 * s4 + 28 * s3 - 23 * s2 - 48 * s + 64 := by
    have hsplit : s3 - 2 * s2 - 3 * s + 8 = (s3 - 2 * s2) + (8 - 3 * s) := by omega
    rw [hsplit]
    have eAB : ((s3 - 2 * s2) + (8 - 3 * s)) * ((s3 - 2 * s2) + (8 - 3 * s))
        = (s3 - 2 * s2) * (s3 - 2 * s2) + 2 * ((s3 - 2 * s2) * (8 - 3 * s)) + (8 - 3 * s) * (8 - 3 * s) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (8 - 3 * s) (s3 - 2 * s2), Int.two_mul]
      omega
    rw [eAB]
    have t1 : (s3 - 2 * s2) * (s3 - 2 * s2) = s6 - 4 * s5 + 4 * s4 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : s3 * (2 * s2) = 2 * s5 := by rw [← Int.mul_assoc, Int.mul_comm s3 2, Int.mul_assoc, h_s3s2]
      have a2 : (2 * s2) * s3 = 2 * s5 := by rw [Int.mul_assoc, h_s2s3]
      have a3 : (2 * s2) * (2 * s2) = 4 * s4 := by
        calc (2 * s2) * (2 * s2) = 2 * (s2 * (2 * s2)) := Int.mul_assoc _ _ _
          _ = 2 * (2 * (s2 * s2)) := by rw [← Int.mul_assoc s2 2 s2, Int.mul_comm s2 2, Int.mul_assoc]
          _ = 4 * s4 := by rw [h_s2s2, ← Int.mul_assoc]; omega
      rw [h_s3s3, a1, a2, a3]; omega
    have t2 : (s3 - 2 * s2) * (8 - 3 * s) = 8 * s3 - 3 * s4 - 16 * s2 + 6 * s3 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : s3 * 8 = 8 * s3 := Int.mul_comm s3 8
      have b2 : s3 * (3 * s) = 3 * s4 := by rw [← Int.mul_assoc, Int.mul_comm s3 3, Int.mul_assoc, h_s3s]
      have b3 : (2 * s2) * 8 = 16 * s2 := by rw [Int.mul_comm (2 * s2) 8, ← Int.mul_assoc]; omega
      have b4 : (2 * s2) * (3 * s) = 6 * s3 := by
        calc (2 * s2) * (3 * s) = 2 * (s2 * (3 * s)) := Int.mul_assoc _ _ _
          _ = 2 * (3 * (s2 * s)) := by rw [← Int.mul_assoc s2 3 s, Int.mul_comm s2 3, Int.mul_assoc]
          _ = 6 * s3 := by rw [h_s2s, ← Int.mul_assoc]; omega
      rw [b1, b2, b3, b4]; omega
    have t3 : (8 - 3 * s) * (8 - 3 * s) = 64 - 48 * s + 9 * s2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : 8 * (3 * s) = 24 * s := by rw [← Int.mul_assoc]; omega
      have c2 : (3 * s) * 8 = 24 * s := by rw [Int.mul_comm (3 * s) 8, ← Int.mul_assoc]; omega
      have c3 : (3 * s) * (3 * s) = 9 * s2 := by
        calc (3 * s) * (3 * s) = 3 * (s * (3 * s)) := Int.mul_assoc _ _ _
          _ = 3 * (3 * (s * s)) := by rw [← Int.mul_assoc s 3 s, Int.mul_comm s 3, Int.mul_assoc]
          _ = 9 * s2 := by change 3 * (3 * s2) = 9 * s2; rw [← Int.mul_assoc]; omega
      rw [c1, c2, c3]; omega
    rw [t1, t2, t3]; omega
  -- Expand Q = s * (s - 3)^2 * (s3 + 2*s2 - 15*s + 16)
  have hQ : s * ((s - 3) * (s - 3)) * (s3 + 2 * s2 - 15 * s + 16)
      = s6 - 4 * s5 - 18 * s4 + 124 * s3 - 231 * s2 + 144 * s := by
    have hs3 : s * ((s - 3) * (s - 3)) = s3 - 6 * s2 + 9 * s := by
      have sq3 : (s - 3) * (s - 3) = s2 - 6 * s + 9 := by
        have h := sq_sub_const s 3
        change (s - 3) * (s - 3) = s2 - 2 * 3 * s + 3 * 3 at h
        omega
      rw [sq3, Int.mul_add, Int.mul_sub]
      have a1 : s * (6 * s) = 6 * s2 := by
        rw [← Int.mul_assoc, Int.mul_comm s 6, Int.mul_assoc]
      have a2 : s * 9 = 9 * s := Int.mul_comm s 9
      rw [h_ss2, a1, a2]
    rw [hs3]
    have hmul : (s3 - 6 * s2 + 9 * s) * (s3 + 2 * s2 - 15 * s + 16)
        = s3 * (s3 + 2 * s2 - 15 * s + 16)
          - (6 * s2) * (s3 + 2 * s2 - 15 * s + 16)
          + (9 * s) * (s3 + 2 * s2 - 15 * s + 16) := by
      rw [Int.add_mul, Int.sub_mul]
    rw [hmul]
    have q1 : s3 * (s3 + 2 * s2 - 15 * s + 16) = s6 + 2 * s5 - 15 * s4 + 16 * s3 := by
      rw [Int.mul_add, Int.mul_sub, Int.mul_add]
      have a1 : s3 * (2 * s2) = 2 * s5 := by rw [← Int.mul_assoc, Int.mul_comm s3 2, Int.mul_assoc, h_s3s2]
      have a2 : s3 * (15 * s) = 15 * s4 := by rw [← Int.mul_assoc, Int.mul_comm s3 15, Int.mul_assoc, h_s3s]
      have a3 : s3 * 16 = 16 * s3 := Int.mul_comm s3 16
      rw [h_s3s3, a1, a2, a3]
    have q2 : (6 * s2) * (s3 + 2 * s2 - 15 * s + 16) = 6 * s5 + 12 * s4 - 90 * s3 + 96 * s2 := by
      rw [Int.mul_assoc]
      have inner : s2 * (s3 + 2 * s2 - 15 * s + 16) = s5 + 2 * s4 - 15 * s3 + 16 * s2 := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_add]
        have a1 : s2 * (2 * s2) = 2 * s4 := by rw [← Int.mul_assoc, Int.mul_comm s2 2, Int.mul_assoc, h_s2s2]
        have a2 : s2 * (15 * s) = 15 * s3 := by rw [← Int.mul_assoc, Int.mul_comm s2 15, Int.mul_assoc, h_s2s]
        have a3 : s2 * 16 = 16 * s2 := Int.mul_comm s2 16
        rw [h_s2s3, a1, a2, a3]
      rw [inner]; omega
    have q3 : (9 * s) * (s3 + 2 * s2 - 15 * s + 16) = 9 * s4 + 18 * s3 - 135 * s2 + 144 * s := by
      rw [Int.mul_assoc]
      have inner : s * (s3 + 2 * s2 - 15 * s + 16) = s4 + 2 * s3 - 15 * s2 + 16 * s := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_add]
        have a1 : s * (2 * s2) = 2 * s3 := by rw [← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc, h_ss2]
        have a2 : s * (15 * s) = 15 * s2 := by rw [← Int.mul_assoc, Int.mul_comm s 15, Int.mul_assoc]
        have a3 : s * 16 = 16 * s := Int.mul_comm s 16
        rw [h_ss3, a1, a2, a3]
      rw [inner]; omega
    rw [q1, q2, q3]; omega
  -- Expand RHS = 16 * (s - 1)^2 * (s - 2)^2
  have hR : 16 * ((s - 1) * (s - 1)) * ((s - 2) * (s - 2))
      = 16 * s4 - 96 * s3 + 208 * s2 - 192 * s + 64 := by
    have sq1 : (s - 1) * (s - 1) = s2 - 2 * s + 1 := by
      have h := sq_sub_const s 1
      change (s - 1) * (s - 1) = s2 - 2 * 1 * s + 1 * 1 at h
      omega
    have sq2 : (s - 2) * (s - 2) = s2 - 4 * s + 4 := by
      have h := sq_sub_const s 2
      change (s - 2) * (s - 2) = s2 - 2 * 2 * s + 2 * 2 at h
      omega
    rw [sq1, sq2, Int.mul_assoc]
    have e12 : (s2 - 2 * s + 1) * (s2 - 4 * s + 4)
        = s4 - 6 * s3 + 13 * s2 - 12 * s + 4 := by
      rw [Int.add_mul, Int.sub_mul, Int.one_mul]
      have r1 : s2 * (s2 - 4 * s + 4) = s4 - 4 * s3 + 4 * s2 := by
        rw [Int.mul_add, Int.mul_sub]
        have a1 : s2 * (4 * s) = 4 * s3 := by rw [← Int.mul_assoc, Int.mul_comm s2 4, Int.mul_assoc, h_s2s]
        have a2 : s2 * 4 = 4 * s2 := Int.mul_comm s2 4
        rw [h_s2s2, a1, a2]
      have r2 : (2 * s) * (s2 - 4 * s + 4) = 2 * s3 - 8 * s2 + 8 * s := by
        rw [Int.mul_assoc]
        have inner : s * (s2 - 4 * s + 4) = s3 - 4 * s2 + 4 * s := by
          rw [Int.mul_add, Int.mul_sub]
          have a1 : s * (4 * s) = 4 * s2 := by rw [← Int.mul_assoc, Int.mul_comm s 4, Int.mul_assoc]
          have a2 : s * 4 = 4 * s := Int.mul_comm s 4
          rw [h_ss2, a1, a2]
        rw [inner]; omega
      rw [r1, r2]; omega
    rw [e12]; omega
  rw [hP, hQ, hR]; omega

/-- Exact polynomial identity certifying c_2(d) < 0 for every d >= 2. -/
theorem c2_strict_negativity_identity (d : Int) :
    (d ^ 6 - 2 * d ^ 4 - 3 * d ^ 2 + 8) ^ 2 - (d * (d ^ 2 - 3)) ^ 2 * radSq d
      = 16 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 := by
  unfold radSq
  let s := d * d
  have h2 : d ^ 2 = s := pow2 d
  have h4 : d ^ 4 = s * s := by rw [pow4]; simp only [s, Int.mul_assoc]
  have h6 : d ^ 6 = s * s * s := by rw [pow6]; simp only [s, Int.mul_assoc]
  rw [h2, h4, h6]
  have hd3 : (d * (s - 3)) ^ 2 = s * ((s - 3) * (s - 3)) := by
    rw [pow2]
    calc (d * (s - 3)) * (d * (s - 3))
        = d * ((s - 3) * (d * (s - 3))) := Int.mul_assoc _ _ _
      _ = d * (d * ((s - 3) * (s - 3))) := by
            rw [← Int.mul_assoc (s - 3) d (s - 3), Int.mul_comm (s - 3) d, Int.mul_assoc]
      _ = s * ((s - 3) * (s - 3)) := (Int.mul_assoc _ _ _).symm
  rw [hd3, pow2 (s * s * s - 2 * (s * s) - 3 * s + 8), pow2 (s - 1), pow2 (s - 2)]
  exact c2_poly_in_s s

/-- Positivity of the rational part d^6 - 2 d^4 - 3 d^2 + 8 > 0 for all d >= 2. -/
theorem c2_pos_part_strictly_pos (d : Int) (hd : d ≥ 2) :
    d ^ 6 - 2 * d ^ 4 - 3 * d ^ 2 + 8 > 0 := by
  let s := d * d
  have h2 : d ^ 2 = s := pow2 d
  have h4 : d ^ 4 = s * s := by rw [pow4]; simp only [s, Int.mul_assoc]
  have h6 : d ^ 6 = s * s * s := by rw [pow6]; simp only [s, Int.mul_assoc]
  rw [h2, h4, h6]
  have hs : s ≥ 4 := d_sq_ge_four hd
  have hfact : s * s * s - 2 * (s * s) - 3 * s + 8 = (s - 2) * (s * s - 3) + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : s * (s * s) = s * s * s := (Int.mul_assoc s s s).symm
    have c3 : s * 3 = 3 * s := Int.mul_comm s 3
    rw [a1, c3]; omega
  rw [hfact]
  have hsm2 : s - 2 > 0 := by omega
  have hss : s * s ≥ 16 := by
    have hnn := sq_nonneg_int (s - 4)
    have e : s * s = (s - 4) * (s - 4) + 8 * s - 16 := by
      rw [sq_sub_const s 4]; omega
    omega
  have hs3 : s * s - 3 > 0 := by omega
  have hp := Int.mul_pos hsm2 hs3
  omega

/-- Strict positivity of the gap 16 (d^2 - 1)^2 (d^2 - 2)^2 > 0 for all d >= 2. -/
theorem c2_gap_strictly_pos (d : Int) (hd : d ≥ 2) :
    16 * (d ^ 2 - 1) ^ 2 * (d ^ 2 - 2) ^ 2 > 0 := by
  have h1 := sq_pos_of_pos (d_sq_sub_one_pos hd)
  have h2 := sq_pos_of_pos (d_sq_sub_two_pos hd)
  have h12 := Int.mul_pos h1 h2
  have h := Int.mul_pos (by omega : (16 : Int) > 0) h12
  rw [← Int.mul_assoc] at h
  exact h

/-- Exact clean identity for c_1(d) - 1/2:
    d^2 R(d)^2 - (d^4 - d^2 - 2)^2 = 4 (d^2 - 1)^3. -/
theorem c1_clean_identity (d : Int) :
    d ^ 2 * radSq d - (d ^ 4 - d ^ 2 - 2) ^ 2 = 4 * (d ^ 2 - 1) ^ 3 := by
  unfold radSq
  let s := d * d
  let s2 := s * s
  let s3 := s2 * s
  let s4 := s3 * s
  have h2 : d ^ 2 = s := pow2 d
  have h4 : d ^ 4 = s2 := by rw [pow4]; simp only [s2, s, Int.mul_assoc]
  have h6 : d ^ 6 = s3 := by rw [pow6]; simp only [s3, s2, s, Int.mul_assoc]
  rw [h2, h4, h6, pow2 (s2 - s - 2), pow3 (s - 1)]
  have h_s2s2 : s2 * s2 = s4 := by dsimp [s4, s3, s2]; rw [← Int.mul_assoc]
  have h_ss2  : s * s2  = s3 := by dsimp [s3, s2]; rw [← Int.mul_assoc]
  have h_ss3  : s * s3  = s4 := by dsimp [s4, s3, s2]; simp only [Int.mul_assoc]
  have h_s2s  : s2 * s  = s3 := rfl
  have e1 : s * (s3 + 2 * s2 - 15 * s + 16) = s4 + 2 * s3 - 15 * s2 + 16 * s := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_add]
    have a1 : s * (2 * s2) = 2 * s3 := by rw [← Int.mul_assoc, Int.mul_comm s 2, Int.mul_assoc, h_ss2]
    have a2 : s * (15 * s) = 15 * s2 := by rw [← Int.mul_assoc, Int.mul_comm s 15, Int.mul_assoc]
    have a3 : s * 16 = 16 * s := Int.mul_comm s 16
    rw [h_ss3, a1, a2, a3]
  have e2 : (s2 - s - 2) * (s2 - s - 2) = s4 - 2 * s3 - 3 * s2 + 4 * s + 4 := by
    have hs : s2 - s - 2 = (s2 - s) - 2 := by omega
    rw [hs, sq_sub_const (s2 - s) 2]
    have f1 : (s2 - s) * (s2 - s) = s4 - 2 * s3 + s2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h_s2s2, h_s2s, h_ss2]; omega
    rw [f1]; omega
  have e3 : 4 * ((s - 1) * (s - 1) * (s - 1)) = 4 * s3 - 12 * s2 + 12 * s - 4 := by
    rw [sq_sub_const s 1]
    have c1 : s2 - 2 * 1 * s + 1 * 1 = s2 - 2 * s + 1 := by omega
    rw [c1, Int.add_mul, Int.sub_mul, Int.one_mul]
    have r1 : s2 * (s - 1) = s3 - s2 := by rw [Int.mul_sub, Int.mul_one]
    have r2 : (2 * s) * (s - 1) = 2 * s2 - 2 * s := by
      rw [Int.mul_assoc, Int.mul_sub, Int.mul_one]; omega
    rw [r1, r2]; omega
  rw [e1, e2, e3]; omega

/-- Strict positivity of 4 (d^2 - 1)^3 > 0 for all d >= 2. -/
theorem c1_excess_strictly_pos (d : Int) (hd : d ≥ 2) :
    4 * (d ^ 2 - 1) ^ 3 > 0 := by
  have h1 := d_sq_sub_one_pos hd
  have h2 := Int.mul_pos h1 (Int.mul_pos h1 h1)
  have h3 : (d ^ 2 - 1) ^ 3 = (d ^ 2 - 1) * ((d ^ 2 - 1) * (d ^ 2 - 1)) := by
    rw [pow3, Int.mul_assoc]
  rw [h3]; omega

/-! ## Theorem Group 3: Exact Weyl-Pauli Probability Sum & Positivity (Theorem 2) -/

/-- Exact universal sum p_00 + 2 p_01 + p_11 = 1 (cleared of common denominator 4 d^2 R). -/
theorem weyl_prob_sum_identity (d R : Int) :
    ((d ^ 2 + 1) * R + d * (d ^ 4 + 2 * d ^ 2 - 7))
      + 2 * (d ^ 2 - 1) * (R - d * (d ^ 2 - 1))
      + ((d ^ 2 + 1) * R + d * (d ^ 2 - 3) ^ 2)
    = 4 * d ^ 2 * R := by
  let s := d * d
  have h2 : d ^ 2 = s := pow2 d
  have h4 : d ^ 4 = s * s := by rw [pow4]; simp only [s, Int.mul_assoc]
  rw [h2, h4, pow2 (s - 3), sq_sub_const s 3]
  have t1 : (s + 1) * R = s * R + R := by rw [Int.add_mul, Int.one_mul]
  have t2 : d * (s * s + 2 * s - 7) = d * (s * s) + 2 * (d * s) - 7 * d := by
    rw [Int.mul_sub, Int.mul_add]
    have a1 : d * (2 * s) = 2 * (d * s) := by rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    have a2 : d * 7 = 7 * d := Int.mul_comm d 7
    rw [a1, a2]
  have t3 : 2 * (s - 1) * (R - d * (s - 1))
      = 2 * (s * R) - 2 * R - 2 * (d * (s * s)) + 4 * (d * s) - 2 * d := by
    rw [Int.mul_sub]
    have p1 : 2 * (s - 1) * R = 2 * (s * R) - 2 * R := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_one]
    have p2 : 2 * (s - 1) * (d * (s - 1)) = 2 * (d * (s * s)) - 4 * (d * s) + 2 * d := by
      have c1 : (s - 1) * (d * (s - 1)) = d * ((s - 1) * (s - 1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (s - 1) d, Int.mul_assoc]
      rw [Int.mul_assoc, c1, sq_sub_const s 1]
      have c2 : s * s - 2 * 1 * s + 1 * 1 = s * s - 2 * s + 1 := by omega
      rw [c2, Int.mul_add, Int.mul_sub, Int.mul_one]
      have c3 : d * (2 * s) = 2 * (d * s) := by rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
      rw [c3]; omega
    rw [p1, p2]; omega
  have t4 : d * (s * s - 2 * 3 * s + 3 * 3) = d * (s * s) - 6 * (d * s) + 9 * d := by
    have c1 : s * s - 2 * 3 * s + 3 * 3 = s * s - 6 * s + 9 := by omega
    rw [c1, Int.mul_add, Int.mul_sub]
    have a1 : d * (6 * s) = 6 * (d * s) := by rw [← Int.mul_assoc, Int.mul_comm d 6, Int.mul_assoc]
    have a2 : d * 9 = 9 * d := Int.mul_comm d 9
    rw [a1, a2]
  have t5 : 4 * s * R = 4 * (s * R) := Int.mul_assoc 4 s R
  rw [t1, t2, t3, t4, t5]; omega

/-- Non-negativity of the radical-free part of p_11(d) for all d >= 2. -/
theorem p11_rad_free_nonneg (d : Int) (hd : d ≥ 2) :
    d * (d ^ 2 - 3) ^ 2 ≥ 0 := by
  exact Int.mul_nonneg (by omega : d ≥ 0) (sq_nonneg (d ^ 2 - 3))

/-- Strict positivity of the radical-free part of p_00(d) for all d >= 2. -/
theorem p00_rad_free_pos (d : Int) (hd : d ≥ 2) :
    d * (d ^ 4 + 2 * d ^ 2 - 7) > 0 := by
  have hd0 : d > 0 := by omega
  have h2 : d ^ 2 ≥ 4 := by rw [pow2]; exact d_sq_ge_four hd
  have h4 : d ^ 4 ≥ 0 := by
    have e : d ^ 4 = (d ^ 2) * (d ^ 2) := by rw [pow4, pow2, Int.mul_assoc]
    rw [e]; exact sq_nonneg_int (d ^ 2)
  exact Int.mul_pos hd0 (by omega : d ^ 4 + 2 * d ^ 2 - 7 > 0)

/-- Exact zero correlation determinant for the local cloner (A=B=C=D) for all d. -/
theorem local_cloner_corr_det_zero (d : Int) :
    ((d + 1) ^ 2) * ((d - 1) ^ 2) - ((d + 1) * (d - 1)) ^ 2 = 0 := by
  rw [pow2 (d + 1), pow2 (d - 1), pow2 ((d + 1) * (d - 1))]
  have h : ((d + 1) * (d + 1)) * ((d - 1) * (d - 1))
      = ((d + 1) * (d - 1)) * ((d + 1) * (d - 1)) := by
    calc ((d + 1) * (d + 1)) * ((d - 1) * (d - 1))
        = (d + 1) * ((d + 1) * ((d - 1) * (d - 1))) := Int.mul_assoc _ _ _
      _ = (d + 1) * (((d + 1) * (d - 1)) * (d - 1)) := by rw [← Int.mul_assoc (d + 1) (d - 1) (d - 1)]
      _ = (d + 1) * (((d - 1) * (d + 1)) * (d - 1)) := by rw [Int.mul_comm (d + 1) (d - 1)]
      _ = (d + 1) * ((d - 1) * ((d + 1) * (d - 1))) := by rw [Int.mul_assoc]
      _ = ((d + 1) * (d - 1)) * ((d + 1) * (d - 1)) := (Int.mul_assoc _ _ _).symm
  rw [h]; omega

/-- Exact 4-parameter normalization symmetry under (A,B) <-> (C,D). -/
def norm4 (d A B C D : Int) : Int :=
  (A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2) * d ^ 2
    + 2 * (A * B + B * C + C * D + D * A) * d
    + 2 * (A * C + B * D)

theorem four_param_norm_swap_ab (d A B C D : Int) :
    norm4 d A B C D = norm4 d C D A B := by
  unfold norm4
  have h1 : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = C ^ 2 + D ^ 2 + A ^ 2 + B ^ 2 := by omega
  have h2 : A * B + B * C + C * D + D * A = C * D + D * A + A * B + B * C := by omega
  have h3 : A * C + B * D = C * A + D * B := by
    rw [Int.mul_comm C A, Int.mul_comm D B]
  rw [h1, h2, h3]

/-! ## Theorem Group 4: Monotonicity Counterexample Certificates (Theorem 3) -/

/-- Exact d = 2 X-state separability certificate: 679^2 > 13 * 88^2. -/
theorem d2_xstate_separability_cert : (679 : Int) ^ 2 > 13 * 88 ^ 2 := by
  decide

/-- Exact d = 2 pure-state clone entanglement certificate: 13 > 9. -/
theorem d2_pure_entangled_cert : (13 : Int) > 9 := by
  decide

/-- Universal all-(d >= 3) strict Nielsen majorization ratio: (3/4)*(d-1) > 6/5 (i.e., 15*(d-1) > 24). -/
theorem nielsen_delta_gt_q_all_d3 (d : Int) (hd : d ≥ 3) :
    15 * (d - 1) > 24 := by
  omega

/-- Universal all-(d >= 3) bound r(d)^2 < 1/64 < 5/36 (from r(d) < 1/(d^2 - 1) <= 1/8). -/
theorem r_bound_npt_all_d3 (d : Int) (hd : d ≥ 3) :
    d ^ 2 - 1 ≥ 8 ∧ 5 * (d ^ 2 - 1) ^ 2 > 36 := by
  have h8 : d ^ 2 - 1 ≥ 8 := by
    rw [pow2]
    have hnn := sq_nonneg_int (d - 3)
    have e : d * d = (d - 3) * (d - 3) + 6 * d - 9 := by
      rw [sq_sub_const d 3]; omega
    omega
  refine ⟨h8, ?_⟩
  have h64 : (d ^ 2 - 1) ^ 2 ≥ 64 := by
    rw [pow2]
    have hnn := sq_nonneg_int ((d ^ 2 - 1) - 8)
    have e : (d ^ 2 - 1) * (d ^ 2 - 1) = ((d ^ 2 - 1) - 8) * ((d ^ 2 - 1) - 8) + 16 * (d ^ 2 - 1) - 64 := by
      rw [sq_sub_const (d ^ 2 - 1) 8]; omega
    omega
  omega

/-! ## Theorem Group 5: Stanley Global ME Optimality & E_F vs E_N Dichotomy (Theorem 4) -/

/-- Exact Stanley equality on K_d: (d - 1)^2 + (d - 1) = d (d - 1). -/
theorem stanley_Kd_identity (d : Int) :
    (d - 1) ^ 2 + (d - 1) = d * (d - 1) := by
  rw [pow2 (d - 1), Int.sub_mul, Int.mul_sub, Int.mul_sub]
  omega

/-- Universal all-(d >= 2) certificate for c_0(d) < 1/(2(d^2 - 1)):
    2(d^2 - 1)^2 - ((d^2 + 1)(d^2 - 1) + (d^2 - 3)^2) = 2 d^2 - 6 > 0. -/
theorem c0_upper_bound_poly (d : Int) (hd : d ≥ 2) :
    2 * (d ^ 2 - 1) ^ 2 - ((d ^ 2 + 1) * (d ^ 2 - 1) + (d ^ 2 - 3) ^ 2) = 2 * d ^ 2 - 6 ∧
    2 * d ^ 2 - 6 > 0 := by
  let s := d * d
  have h2 : d ^ 2 = s := pow2 d
  rw [h2]
  refine ⟨?_, by have hs := d_sq_ge_four hd; omega⟩
  rw [pow2 (s - 1), pow2 (s - 3), sq_sub_const s 1, sq_sub_const s 3]
  have e2 : (s + 1) * (s - 1) = s * s - 1 := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  rw [e2]; omega

/-- Exact Stanley threshold inequality for d >= 3: (d^2 - 1) - (2 d - 1) = d(d - 2) > 0. -/
theorem stanley_threshold_d3 (d : Int) (hd : d ≥ 3) :
    (d ^ 2 - 1) - (2 * d - 1) = d * (d - 2) ∧ d * (d - 2) > 0 := by
  refine ⟨?_, Int.mul_pos (by omega : d > 0) (by omega : d - 2 > 0)⟩
  rw [pow2, Int.mul_sub]
  have c2 : d * 2 = 2 * d := Int.mul_comm d 2
  rw [c2]; omega

/-- Exact Stanley threshold inequality at d = 2: 98^2 > 49 * 52. -/
theorem stanley_threshold_d2 : (98 : Int) ^ 2 > 49 * 52 := by
  decide

/-- Exact d = 2 and d = 3 logarithmic negativity half-bound violation certificates. -/
theorem en_exceeds_half_d2_d3 : (1300 : Int) > 1156 ∧ (1737 : Int) > 1225 := by
  decide

/-- Exact linear Terhal-Vollbrecht regime threshold for d >= 7: d^2 - 8 d + 8 > 0. -/
theorem ef_linear_regime_d7 (d : Int) (hd : d ≥ 7) :
    d ^ 2 - 8 * d + 8 > 0 := by
  rw [pow2]
  have hnn := sq_nonneg_int (d - 7)
  have e : d * d - 8 * d + 8 = (d - 7) * (d - 7) + 6 * d - 41 := by
    rw [sq_sub_const d 7]; omega
  omega

/-- Exact drop-rate certificate for E_F(C_d(|Phi_d>)) < (1/2) log2(d) for all d >= 7. -/
theorem ef_half_bound_drop_d7 (d : Int) (hd : d ≥ 7) :
    d * (2 * d ^ 2 - 2 * d - 2) - 2 * (d ^ 2 - 1) * (d - 2) = 2 * d ^ 2 - 4 ∧
    2 * d ^ 2 - 4 > 0 := by
  refine ⟨?_, by have h := d_sq_sub_two_pos (by omega : d ≥ 2); omega⟩
  rw [pow2]
  have lhs1 : d * (2 * (d * d) - 2 * d - 2) = 2 * (d * (d * d)) - 2 * (d * d) - 2 * d := by
    rw [Int.mul_sub, Int.mul_sub]
    have a1 : d * (2 * (d * d)) = 2 * (d * (d * d)) := by rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    have a2 : d * (2 * d) = 2 * (d * d) := by rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
    have a3 : d * 2 = 2 * d := Int.mul_comm d 2
    rw [a1, a2, a3]
  have lhs2 : 2 * (d * d - 1) * (d - 2) = 2 * (d * (d * d)) - 4 * (d * d) - 2 * d + 4 := by
    rw [Int.mul_assoc]
    have inner : (d * d - 1) * (d - 2) = d * (d * d) - 2 * (d * d) - d + 2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_assoc, Int.mul_comm (d * d) 2]; omega
    rw [inner]; omega
  rw [lhs1, lhs2]; omega

/-! ## Theorem Group 6: Exact Asymmetric Cubic Characteristic Polynomial (Theorem 5) -/

/-- Exact asymmetric cubic P_d(mu; s) at s = 0 evaluated at mu = 1 gives 0. -/
theorem asym_cubic_s0_mu1 (d : Int) :
    d ^ 2 * (d ^ 2 - 1) * 1 ^ 3 - d ^ 4 * 1 ^ 2 + d ^ 2 * 1 = 0 := by
  rw [pow2, pow4]
  have h1 : (1 : Int) ^ 3 = 1 := by decide
  have h2 : (1 : Int) ^ 2 = 1 := by decide
  rw [h1, h2, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_sub, Int.mul_one]
  simp only [Int.mul_assoc]
  omega

/-- Exact asymmetric cubic P_d(mu; s) cleared at (mu = 1/2, s = 1/4) vanishes identically. -/
theorem asym_cubic_symmetric_root_half (d : Int) :
    d ^ 2 * (d ^ 2 - 1) - 2 * d ^ 4 + (4 * d ^ 2 + (d ^ 4 - 3 * d ^ 2 + 4)) - 4 = 0 := by
  rw [pow2, pow4, Int.mul_sub, Int.mul_one]
  simp only [Int.mul_assoc]
  omega

/-- Exact factorization of 16 * P_d(mu; 1/4) in u = 2 mu for all integers d, u. -/
theorem asym_cubic_symmetric_factorization (d u : Int) :
    2 * d ^ 2 * (d ^ 2 - 1) * u ^ 3 - 4 * d ^ 4 * u ^ 2
      + (8 * d ^ 2 + 2 * (d ^ 4 - 3 * d ^ 2 + 4)) * u - 8
    = (u - 1) * (2 * d ^ 2 * (d ^ 2 - 1) * u ^ 2 - 2 * d ^ 2 * (d ^ 2 + 1) * u + 8) := by
  let s := d * d
  let s2 := s * s
  let u2 := u * u
  let u3 := u2 * u
  have h2 : d ^ 2 = s := pow2 d
  have h4 : d ^ 4 = s2 := by rw [pow4]; simp only [s2, s, Int.mul_assoc]
  have hu2 : u ^ 2 = u2 := pow2 u
  have hu3 : u ^ 3 = u3 := pow3 u
  rw [h2, h4, hu2, hu3]
  -- Rewrite LHS in terms of s2*u3, s*u3, s2*u2, s*u2, s2*u, s*u, u
  have hL1 : 2 * s * (s - 1) * u3 = 2 * (s2 * u3) - 2 * (s * u3) := by
    have k1 : 2 * s * (s - 1) = 2 * s2 - 2 * s := by
      rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 s s]
    rw [k1, Int.sub_mul, Int.mul_assoc 2 s2 u3, Int.mul_assoc 2 s u3]
  have hL2 : (8 * s + 2 * (s2 - 3 * s + 4)) * u = 2 * (s2 * u) + 2 * (s * u) + 8 * u := by
    have : 8 * s + 2 * (s2 - 3 * s + 4) = 2 * s2 + 2 * s + 8 := by omega
    rw [this, Int.add_mul, Int.add_mul, Int.mul_assoc 2 s2 u, Int.mul_assoc 2 s u]
  -- Rewrite RHS = (u - 1) * M
  have hM : 2 * s * (s - 1) * u2 - 2 * s * (s + 1) * u + 8
      = 2 * (s2 * u2) - 2 * (s * u2) - 2 * (s2 * u) - 2 * (s * u) + 8 := by
    have m1 : 2 * s * (s - 1) * u2 = 2 * (s2 * u2) - 2 * (s * u2) := by
      have k1 : 2 * s * (s - 1) = 2 * s2 - 2 * s := by
        rw [Int.mul_sub, Int.mul_one, Int.mul_assoc 2 s s]
      rw [k1, Int.sub_mul, Int.mul_assoc 2 s2 u2, Int.mul_assoc 2 s u2]
    have m2 : 2 * s * (s + 1) * u = 2 * (s2 * u) + 2 * (s * u) := by
      have k2 : 2 * s * (s + 1) = 2 * s2 + 2 * s := by
        rw [Int.mul_add, Int.mul_one, Int.mul_assoc 2 s s]
      rw [k2, Int.add_mul, Int.mul_assoc 2 s2 u, Int.mul_assoc 2 s u]
    rw [m1, m2]; omega
  rw [hL1, hL2, hM, Int.sub_mul, Int.one_mul]
  have hR : u * (2 * (s2 * u2) - 2 * (s * u2) - 2 * (s2 * u) - 2 * (s * u) + 8)
      = 2 * (s2 * u3) - 2 * (s * u3) - 2 * (s2 * u2) - 2 * (s * u2) + 8 * u := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have a1 : u * (2 * (s2 * u2)) = 2 * (s2 * u3) := by
      rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
      have : u * (s2 * u2) = s2 * u3 := by
        rw [← Int.mul_assoc, Int.mul_comm u s2, Int.mul_assoc, Int.mul_comm u u2]
      rw [this]
    have a2 : u * (2 * (s * u2)) = 2 * (s * u3) := by
      rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
      have : u * (s * u2) = s * u3 := by
        rw [← Int.mul_assoc, Int.mul_comm u s, Int.mul_assoc, Int.mul_comm u u2]
      rw [this]
    have a3 : u * (2 * (s2 * u)) = 2 * (s2 * u2) := by
      rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
      have : u * (s2 * u) = s2 * u2 := by
        rw [← Int.mul_assoc, Int.mul_comm u s2, Int.mul_assoc]
      rw [this]
    have a4 : u * (2 * (s * u)) = 2 * (s * u2) := by
      rw [← Int.mul_assoc, Int.mul_comm u 2, Int.mul_assoc]
      have : u * (s * u) = s * u2 := by
        rw [← Int.mul_assoc, Int.mul_comm u s, Int.mul_assoc]
      rw [this]
    have a5 : u * 8 = 8 * u := Int.mul_comm u 8
    rw [a1, a2, a3, a4, a5]
  have h4u : 4 * s2 * u2 = 4 * (s2 * u2) := Int.mul_assoc 4 s2 u2
  rw [hR, h4u]; omega

/-! ## Theorem Group 7: Universal E_F Contraction Polynomial Identities (Theorem 4) -/

/-- Exact identity c_0 + 2 c_2 = (A + 2 B)^2 + 2 (d - 2) B^2 >= 0 for all d >= 2. -/
theorem ef_contraction_c0_plus_2c2 (d A B : Int) :
    A ^ 2 + 2 * (d * B ^ 2 + 2 * A * B) = (A + 2 * B) ^ 2 + 2 * (d - 2) * B ^ 2 := by
  rw [pow2 A, pow2 B, pow2 (A + 2 * B)]
  have e1 : (A + 2 * B) * (A + 2 * B) = A * A + 4 * (A * B) + 4 * (B * B) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : A * (2 * B) = 2 * (A * B) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    have a2 : (2 * B) * A = 2 * (A * B) := by rw [Int.mul_assoc, Int.mul_comm B A]
    have a3 : (2 * B) * (2 * B) = 4 * (B * B) := by
      calc (2 * B) * (2 * B) = 2 * (B * (2 * B)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (B * B)) := by rw [← Int.mul_assoc B 2 B, Int.mul_comm B 2, Int.mul_assoc]
        _ = 4 * (B * B) := by rw [← Int.mul_assoc]; omega
    rw [a1, a2, a3]; omega
  have e2 : 2 * (d - 2) * (B * B) = 2 * (d * (B * B)) - 4 * (B * B) := by
    rw [Int.mul_assoc, Int.sub_mul]
    have c2 : 2 * (B * B) = 2 * (B * B) := rfl
    omega
  have e3 : 2 * (d * (B * B) + 2 * A * B) = 2 * (d * (B * B)) + 4 * (A * B) := by
    rw [Int.mul_add, Int.mul_assoc 2 A B]; omega
  rw [e1, e2, e3]; omega

/-- Exact identity for 1/2 - k = (A + 2 B)^2 + (d^2 + 2 d - 5) B^2 modulo normalization:
    ((d^2 + 1)(A^2 + B^2) + 4 d A B) - (d^2 A^2 + (2 - 2 d) B^2 + (4 d - 4) A B)
    = (A + 2 B)^2 + (d^2 + 2 d - 5) B^2. -/
theorem ef_contraction_half_minus_k (d A B : Int) :
    ((d ^ 2 + 1) * (A ^ 2 + B ^ 2) + 4 * d * A * B)
      - (d ^ 2 * A ^ 2 + (2 - 2 * d) * B ^ 2 + (4 * d - 4) * A * B)
    = (A + 2 * B) ^ 2 + (d ^ 2 + 2 * d - 5) * B ^ 2 := by
  let s := d * d
  have hs : d ^ 2 = s := pow2 d
  rw [hs, pow2 A, pow2 B, pow2 (A + 2 * B)]
  have e1 : (A + 2 * B) * (A + 2 * B) = A * A + 4 * (A * B) + 4 * (B * B) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have a1 : A * (2 * B) = 2 * (A * B) := by rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
    have a2 : (2 * B) * A = 2 * (A * B) := by rw [Int.mul_assoc, Int.mul_comm B A]
    have a3 : (2 * B) * (2 * B) = 4 * (B * B) := by
      calc (2 * B) * (2 * B) = 2 * (B * (2 * B)) := Int.mul_assoc _ _ _
        _ = 2 * (2 * (B * B)) := by rw [← Int.mul_assoc B 2 B, Int.mul_comm B 2, Int.mul_assoc]
        _ = 4 * (B * B) := by rw [← Int.mul_assoc]; omega
    rw [a1, a2, a3]; omega
  have hL1 : (s + 1) * (A * A + B * B) = s * (A * A) + s * (B * B) + A * A + B * B := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add]; omega
  have hL2 : 4 * d * A * B = 4 * (d * (A * B)) := by
    rw [Int.mul_assoc 4 d A, Int.mul_assoc 4 (d * A) B, Int.mul_assoc d A B]
  have hL3 : (2 - 2 * d) * (B * B) = 2 * (B * B) - 2 * (d * (B * B)) := by
    rw [Int.sub_mul, Int.mul_assoc 2 d (B * B)]
  have hL4 : (4 * d - 4) * A * B = 4 * (d * (A * B)) - 4 * (A * B) := by
    rw [Int.mul_assoc (4 * d - 4) A B, Int.sub_mul, Int.mul_assoc 4 d (A * B)]
  have hR2 : (s + 2 * d - 5) * (B * B) = s * (B * B) + 2 * (d * (B * B)) - 5 * (B * B) := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_assoc 2 d (B * B)]
  rw [e1, hL1, hL2, hL3, hL4, hR2]; omega

end KncCloning

#print axioms KncCloning.radicand_decomp
#print axioms KncCloning.radicand_upper_bracket
#print axioms KncCloning.radicand_lower_bracket
#print axioms KncCloning.c2_strict_negativity_identity
#print axioms KncCloning.c2_pos_part_strictly_pos
#print axioms KncCloning.c2_gap_strictly_pos
#print axioms KncCloning.c1_clean_identity
#print axioms KncCloning.c1_excess_strictly_pos
#print axioms KncCloning.weyl_prob_sum_identity
#print axioms KncCloning.p11_rad_free_nonneg
#print axioms KncCloning.p00_rad_free_pos
#print axioms KncCloning.local_cloner_corr_det_zero
#print axioms KncCloning.four_param_norm_swap_ab
#print axioms KncCloning.d2_xstate_separability_cert
#print axioms KncCloning.d2_pure_entangled_cert
#print axioms KncCloning.nielsen_delta_gt_q_all_d3
#print axioms KncCloning.r_bound_npt_all_d3
#print axioms KncCloning.stanley_Kd_identity
#print axioms KncCloning.c0_upper_bound_poly
#print axioms KncCloning.stanley_threshold_d3
#print axioms KncCloning.stanley_threshold_d2
#print axioms KncCloning.en_exceeds_half_d2_d3
#print axioms KncCloning.ef_linear_regime_d7
#print axioms KncCloning.ef_half_bound_drop_d7
#print axioms KncCloning.asym_cubic_s0_mu1
#print axioms KncCloning.asym_cubic_symmetric_root_half
#print axioms KncCloning.asym_cubic_symmetric_factorization
#print axioms KncCloning.ef_contraction_c0_plus_2c2
#print axioms KncCloning.ef_contraction_half_minus_k
