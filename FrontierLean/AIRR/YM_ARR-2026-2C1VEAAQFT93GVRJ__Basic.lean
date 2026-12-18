/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-2C1VEAAQFT93GVRJ/
  Paper: Volume Products of Root-Lattice Voronoi Cells, Gosset Polytopes and Demicubes: Exact Values Derived from Classical Data
  Source: papers/2026/12/2C/ARR-2026-2C1VEAAQFT93GVRJ/src/lean/Basic.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
  MSI Frontier #16 - Cycle 18, v2 (Layer 3: pure-Init Lean 4.36.0, no Mathlib).

  SCOPE. This file contains 16 theorems about natural-number and integer
  arithmetic only. Each one is the "arithmetic shadow" of a step in the paper:
  a cleared-denominator identity or inequality between the integers that occur
  in a volume computation (with sqrt 2 and sqrt 3 factored out by hand).
  Nothing here formalises polytopes, polarity, convexity, Voronoi cells,
  volume, or the number pi. The geometric content of the paper is proved in
  the manuscript and, where finite, checked by the exact-rational Python
  certificates; Lean certifies only that the final integer arithmetic is right.
  All theorem names carry the prefix `arith_` to make this explicit.

  No external dependencies; axioms used: at most `propext` and `Quot.sound`.
-/

namespace EqPuzzleLieVoronoi

/-- L1 [integer arithmetic only]. Identity 2^(n+1) (2^n - n) 2^n = 2 (2^n - n) 4^n, for all n. -/
theorem arith_dn_ratio_identity (n : Nat) :
    2 ^ (n + 1) * (2 ^ n - n) * 2 ^ n = 2 * (2 ^ n - n) * 4 ^ n := by
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    calc 4 ^ n = (2 * 2) ^ n := rfl
      _ = 2 ^ n * 2 ^ n := Nat.mul_pow 2 2 n
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2, h4]
  calc 2 * 2 ^ n * (2 ^ n - n) * 2 ^ n
      = 2 * (2 ^ n * (2 ^ n - n)) * 2 ^ n := by rw [Nat.mul_assoc 2]
    _ = 2 * ((2 ^ n - n) * 2 ^ n) * 2 ^ n := by rw [Nat.mul_comm (2 ^ n) (2 ^ n - n)]
    _ = 2 * (2 ^ n - n) * 2 ^ n * 2 ^ n := by rw [← Nat.mul_assoc 2 (2 ^ n - n)]
    _ = 2 * (2 ^ n - n) * (2 ^ n * 2 ^ n) := Nat.mul_assoc _ _ _

/-- L2 [integer arithmetic only]. Inequality 2^(n+1) (2^n - n) > 4^n, for all n >= 3. -/
theorem arith_dn_ratio_gt_one (n : Nat) (hn : n ≥ 3) :
    2 ^ (n + 1) * (2 ^ n - n) > 4 ^ n := by
  have hpow : 2 ^ n > 2 * n := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 3
      · have : m = 2 := by omega
        subst this
        decide
      · have hm3 : m ≥ 3 := by omega
        have hih := ih hm3
        rw [Nat.pow_succ]
        omega
  have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by
    calc 4 ^ n = (2 * 2) ^ n := rfl
      _ = 2 ^ n * 2 ^ n := Nat.mul_pow 2 2 n
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hsub : 2 * (2 ^ n - n) > 2 ^ n := by omega
  have hpos : 2 ^ n > 0 := Nat.two_pow_pos n
  rw [h2, h4]
  calc 2 * 2 ^ n * (2 ^ n - n)
      = 2 ^ n * (2 * (2 ^ n - n)) := by
          rw [Nat.mul_comm 2 (2 ^ n), Nat.mul_assoc]
    _ > 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_pos_left hsub hpos

/-- L3 [integer arithmetic only]. Closed comparisons of (n+1) binom(2n,n) with 2^(n+1) (2^n - n) at n = 3, 4, 10, 11. -/
theorem arith_an_dn_comparison_n3_n4_n10_n11 :
    (4 * 20 = 2 ^ 4 * (2 ^ 3 - 3)) ∧
    (5 * 70 < 2 ^ 5 * (2 ^ 4 - 4)) ∧
    (11 * 184756 < 2 ^ 11 * (2 ^ 10 - 10)) ∧
    (12 * 705432 > 2 ^ 12 * (2 ^ 11 - 11)) := by
  decide

/-- L4 [integer arithmetic only]. Identities (n-2)+1 = n-1 and 2^n (n-2) + 2^(n-1) 2 = 2^n (n-1), for all n >= 3. -/
theorem arith_demicube_polar_volume_identity (n : Nat) (hn : n ≥ 3) :
    (n - 2) + 1 = n - 1 ∧ 2 ^ n * (n - 2) + 2 ^ (n - 1) * 2 = 2 ^ n * (n - 1) := by
  constructor
  · omega
  · have h2 : 2 ^ (n - 1) * 2 = 2 ^ n := by
      have : (n - 1) + 1 = n := by omega
      calc 2 ^ (n - 1) * 2 = 2 ^ ((n - 1) + 1) := (Nat.pow_succ 2 (n - 1)).symm
        _ = 2 ^ n := by rw [this]
    rw [h2]
    calc 2 ^ n * (n - 2) + 2 ^ n
        = 2 ^ n * (n - 2) + 2 ^ n * 1 := by rw [Nat.mul_one]
      _ = 2 ^ n * ((n - 2) + 1) := (Nat.mul_add _ _ _).symm
      _ = 2 ^ n * (n - 1) := by
          have : (n - 2) + 1 = n - 1 := by omega
          rw [this]

/-- L5 [integer arithmetic only]. Integer inequality n - 2k <= n - 2 for k >= 1. -/
theorem arith_sign_vector_dot_bound (n k : Nat) (hk : k ≥ 1) :
    (n : Int) - 2 * (k : Int) ≤ (n : Int) - 2 := by
  omega

/-- L6 [integer arithmetic only]. Closed evaluations of the demicube ratio at n = 3..6 and comparisons with 43/36 at n = 5, 7, 8. -/
theorem arith_demicube_ratio_table_n3_to_n8 :
    (2 * (6 - 4) * 3 = 2 * 1 * 6) ∧
    (3 * (24 - 8) = 2 * 24) ∧
    (4 * (120 - 16) * 45 = 52 * 3 * 120) ∧
    (5 * (720 - 32) * 36 = 43 * 4 * 720) ∧
    (52 * 36 < 43 * 45) ∧
    (6 * (5040 - 64) * 36 < 43 * 5 * 5040) ∧
    (7 * (40320 - 128) * 36 < 43 * 6 * 40320) := by
  decide

/-- L7 [integer arithmetic only]. Sums 2160, 17280, 19440 and the factorisations 696729600 = 2160*322560 = 17280*40320. -/
theorem arith_e8_facet_normal_counts :
    (16 + 1120 + 1024 = 2160) ∧
    (1024 + 8960 + 7168 + 128 = 17280) ∧
    (2160 + 17280 = 19440) ∧
    (696729600 = 2160 * 322560) ∧
    (696729600 = 17280 * 40320) := by
  decide

/-- L8 [integer arithmetic only]. Cleared-denominator form of 48/7 + 9/7 = 57/7 and of 57/7 = (2565/512) 4^8/8!; 2565 > 5*512. -/
theorem arith_e8_volume_sum :
    (2160 * 128 * 7 = 48 * 40320) ∧
    (17280 * 3 * 7 = 9 * 40320) ∧
    (48 + 9 = 57) ∧
    (57 * 40320 * 512 = 2565 * 7 * 4 ^ 8) ∧
    (2565 > 5 * 512) := by
  decide

/-- L9 [integer arithmetic only]. Cleared-denominator forms of the three polar-volume recursion steps (and of 16/45). -/
theorem arith_gosset_polar_recursion :
    (32 * 4 * 45 = 16 * 3 * 120) ∧
    (27 * 3 ^ 5 * 16 * 40 = 243 * 6 * 2 * 2 ^ 5 * 45) ∧
    (56 * 2 ^ 6 * 243 * 15 = 64 * 7 * 3 ^ 6 * 40) ∧
    (240 * 64 = 8 * 2 ^ 7 * 15) := by
  decide

/-- L10 [integer arithmetic only]. Cleared-denominator arithmetic for the volume of 2_21 and the product 729/80. -/
theorem arith_gosset_221_volume :
    (72 * 10 = 6 * 120) ∧
    (27 * 4 * 5 = 2 * 6 * 15 * 3) ∧
    (1 + 4 = 5) ∧
    (1 * 243 * 3 * 80 = 729 * 2 * 40) := by
  decide

/-- L11 [integer arithmetic only]. Cleared-denominator arithmetic for the volume of 3_21 and the product 4352/525. -/
theorem arith_gosset_321_volume :
    (576 * 3 * 35 = 6 * 7 * 720 * 2) ∧
    (126 * 4 * 35 = 28 * 7 * 45 * 2) ∧
    (6 + 28 = 34) ∧
    (34 * 64 * 2 = 4352) ∧
    (35 * 15 = 525) ∧
    (Nat.gcd 4352 525 = 1) := by
  decide

/-- L12 [integer arithmetic only]. Cleared-denominator arithmetic for the volumes of P(E_6), P(E_7) and the products 117/10, 296/35. -/
theorem arith_e6_e7_volume :
    (416 * 15 = 13 * 15 * 32) ∧
    (54 * 13 * 10 = 39 * 6 * 2 * 15) ∧
    (39 * 3 = 117) ∧
    (576 * 2 * 35 = 8 * 7 * 720) ∧
    (56 * 1 = 4 * 7 * 2) ∧
    (8 + 4 * 35 = 148) ∧
    (148 * 2 = 296) ∧
    (Nat.gcd 296 35 = 1) := by
  decide

/-- L13 [integer arithmetic only]. 2106^4 * 7^3 < 32832^3 * 5^4, with the two products defining 2106/5 and 32832/7. -/
theorem arith_eff_e6_lt_e8_integer_form :
    (117 * 36 * 5 = 2106 * 10) ∧
    (57 * 576 = 32832) ∧
    (2106 ^ 4 * 7 ^ 3 < 32832 ^ 3 * 5 ^ 4) := by
  decide

/-- L14 [integer arithmetic only]. Six closed integer inequalities (rational comparisons in dimension 6, cleared denominators). -/
theorem arith_ordering_dim6 :
    (7 ^ 7 * 45 < 256 * 720 * 720) ∧
    (256 * 36 < 43 * 256) ∧
    (43 * 256 * 60 < 539 * 36 * 45) ∧
    (539 * 80 < 729 * 60) ∧
    (729 * 45 < 464 * 80) ∧
    (464 * 10 < 117 * 45) := by
  decide

/-- L15 [integer arithmetic only]. Six closed integer inequalities (rational comparisons in dimension 7, cleared denominators). -/
theorem arith_ordering_dim7 :
    (8 ^ 8 * 315 < 1024 * 5040 * 5040) ∧
    (5 * 5040 < 6 * (5040 - 64)) ∧
    (6 * (5040 - 64) * 4 ^ 7 < 5 * 8 * 3432 * 5040) ∧
    (8 * 3432 < 256 * 121) ∧
    (256 * 121 * 525 < 4352 * 5040) ∧
    (4352 * 35 < 296 * 525) := by
  decide

/-- L16 [integer arithmetic only]. Five closed integer inequalities (rational comparisons in dimension 8, cleared denominators). -/
theorem arith_ordering_dim8 :
    (9 ^ 9 * 315 < 512 * 40320 * 40320) ∧
    (6 * 40320 < 7 * (40320 - 128)) ∧
    (7 * (40320 - 128) * 4 ^ 8 < 6 * 9 * 12870 * 40320) ∧
    (9 * 12870 < 512 * 248) ∧
    (512 * 248 * 7 < 57 * 40320) := by
  decide

end EqPuzzleLieVoronoi
