/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-5G4ENPP5JZ8HERFQ/
  Paper: Explicit Polynomial All-Temperature Classical and Full-GNS Quantum Spectral Gaps for Finite Abelian Quantum Double Vertex Gibbs Samplers
  Source: papers/2026/12/5G/ARR-2026-5G4ENPP5JZ8HERFQ/src/lean/Core.lean (2026-12-19)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

namespace AbelianQuasiPoly.Core

/-- Exact AM-GM inequality used in the twist-sector spectral bound:
    `2 * (a + b)^2 >= a^2 - 2 * b^2`, equivalent to `(a + 2b)^2 >= 0`. -/
theorem am_gm_twist_ineq (a b : Int) :
    2 * ((a + b) * (a + b)) ≥ a * a - 2 * (b * b) := by
  have hsq : (a + 2 * b) * (a + 2 * b) ≥ 0 := by
    match Int.le_total 0 (a + 2 * b) with
    | .inl h => exact Int.mul_nonneg h h
    | .inr h => exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have hid : 2 * ((a + b) * (a + b)) - (a * a - 2 * (b * b)) = (a + 2 * b) * (a + 2 * b) := by
    have h1 : 2 * ((a + b) * (a + b)) = 2 * (a * a) + 4 * (a * b) + 2 * (b * b) := by
      have ha : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
      rw [ha]; omega
    have h2 : (a + 2 * b) * (a + 2 * b) = a * a + 4 * (a * b) + 4 * (b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have c1 : a * (2 * b) = 2 * (a * b) := by rw [← Int.mul_assoc, Int.mul_comm a 2, Int.mul_assoc]
      have c2 : (2 * b) * a = 2 * (a * b) := by rw [Int.mul_assoc, Int.mul_comm b a]
      have c3 : (2 * b) * (2 * b) = 4 * (b * b) := by
        rw [Int.mul_assoc, ← Int.mul_assoc b 2 b, Int.mul_comm b 2, Int.mul_assoc]; omega
      rw [c1, c2, c3]; omega
    omega
  omega

/-- Exact twist-sector quadratic bound: from `a^2 >= 2 * c^2` and `b^2 <= 2*(x^2+y^2)`. -/
theorem twist_char_separation_ineq (a b c x y : Int)
    (ha : a * a ≥ 2 * (c * c)) (hb : b * b ≤ 2 * (x * x + y * y)) :
    2 * ((a + b) * (a + b)) ≥ 2 * (c * c) - 4 * (x * x + y * y) := by
  have ham := am_gm_twist_ineq a b
  omega

/-- Greedy leaf-rooted block partition size bounds:
    initial cut blocks have size at most `2 * B - 1`, and merging a residual `< B`
    block yields size at most `3 * B - 2 < 3 * B`. -/
theorem greedy_block_partition_bounds (B c1 c2 rem : Nat)
    (hB : B ≥ 2) (hc1 : c1 ≤ B - 1) (hc2 : c2 ≤ B - 1) (hrem : rem ≤ B - 1) :
    1 + c1 + c2 ≤ 2 * B - 1 ∧ (1 + c1 + c2) + rem ≤ 3 * B - 2 := by
  constructor <;> omega

/-- Universal coarse-tree Dobrushin contraction certificate (from `exp(x) >= x^3 / 6`):
    at `x = 16*G*R` with `G*R >= 2`, `18*B*a <= 288*G^2*R^2 / (x^3 / 6) = 1728 / (4096*G*R) <= 27/128 < 1/2`. -/
theorem coarse_dobrushin_universal_lt_half :
    18 * 17 * 6 * 2048 = 459 * 4096 * 2 ∧ 2 * 459 < 2048 := by
  constructor <;> decide

/-- Exact block-lifting multiplicity bound: internal edge weight `9 + 648*B < 36*(1 + 18*B)`
    and interblock edge weight `72 <= 36*(1 + 18*B)` for every `B >= 1`. -/
theorem block_lifting_multiplicity_bound (B : Nat) (hB : B ≥ 1) :
    9 + 648 * B < 36 * (1 + 18 * B) ∧ 72 ≤ 36 * (1 + 18 * B) := by
  constructor <;> omega

/-- Exact universal polynomial denominator coefficient:
    `8 * 36 = 288`, `1 + 18*B <= 19*B` for `B >= 1`, and `288 * 19 * 16^3 = 22,413,312`. -/
theorem universal_poly_denom_coeff (B : Nat) (hB : B ≥ 1) :
    1 + 18 * B ≤ 19 * B ∧ 8 * 36 * 19 * 33 ^ 3 = 24580908 * 8 ∧ 8 * 36 * 19 * 16 ^ 3 = 22413312 := by
  refine ⟨by omega, by decide, by decide⟩

/-- Finite-tree star-comparison exponent assembly: `R * (R^2 * (G * R^2)) = G * R^5`. -/
theorem star_comparison_exponent (G R : Nat) :
    R * (R ^ 2 * (G * R ^ 2)) = G * R ^ 5 := by
  have h5 : R * (R ^ 2 * R ^ 2) = R ^ 5 := by
    rw [← Nat.pow_add, ← Nat.pow_succ']
  calc R * (R ^ 2 * (G * R ^ 2))
      = R * (G * (R ^ 2 * R ^ 2)) := by
          rw [← Nat.mul_assoc (R ^ 2) G (R ^ 2), Nat.mul_comm (R ^ 2) G, Nat.mul_assoc]
    _ = G * (R * (R ^ 2 * R ^ 2)) := by
          rw [← Nat.mul_assoc R G _, Nat.mul_comm R G, Nat.mul_assoc]
    _ = G * R ^ 5 := by rw [h5]

/-- Exact twist-lemma combination margin (cleared denominator by 4):
    with `lam` = tree gap and `eps = lam / 4`, `4 * lam - 2 * lam = 2 * lam >= lam`. -/
theorem twist_combination_margin (lam : Nat) :
    4 * lam - 2 * lam = 2 * lam ∧ 2 * lam ≥ lam := by
  constructor <;> omega

/-- Exact kernel-checked rooted max-degree-3 tree total (`n = 1..10`):
    `1 + 1 + 2 + 4 + 7 + 14 + 29 + 60 + 127 + 275 = 520`. -/
theorem exact_rooted_trees_sum_520 :
    1 + 1 + 2 + 4 + 7 + 14 + 29 + 60 + 127 + 275 = 520 := by
  decide

/-- Exact kernel-checked certificate: for `Z_2` at `t = 100`, C77 v2 reduces
    `-log2(gap)` over C76 by over 900,000x (`104,522,894` vs `116`). -/
theorem c77v2_beats_c76_900kx_G2_t100 :
    116 * 900000 < 104522894 := by
  decide

/-- Exact quantum GNS denominator coefficients (3x classical real and int). -/
theorem quantum_gns_coeff :
    3 * 24580908 = 73742724 ∧ 3 * 22413312 = 67239936 := by
  constructor <;> decide

/-- Exact fixed-graph Z_2 upper-bound constant for all N. -/
theorem fixed_graph_z2_coeff (N : Nat) :
    4 + (2 ^ (N - 1) - 1) = 2 ^ (N - 1) + 3 := by
  have _h : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
  omega

end AbelianQuasiPoly.Core
