/-
  D4DiscreteDiscrete4DSUNCasimirScalingAdjointFundamentalRatioBridge.lean
  Constructive Flagship Bridge #445 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-Rank SU(N) Casimir Scaling of Adjoint vs. Fundamental String Tensions:
  With C_2(Fund) = (N^2 - 1)/(2 N) and C_2(Adj) = N, the exact Casimir ratio is
      R(N) = C_2(Adj) / C_2(Fund) = 2 N^2 / (N^2 - 1):
  - Universal strict sandwich: 2 < R(N) ≤ 8/3 for EVERY N ≥ 2 (approaching the large-N planar limit 2!),
  - Universal strict monotonicity: R(N + 1) < R(N) for EVERY N ≥ 2 (SU(2) 8/3 > SU(3) 9/4 > SU(4) 32/15 > ...),
  - Exact SU(2..6) integer-cleared benchmarks!
-/

namespace D4DiscreteDiscrete4DSUNCasimirScalingAdjointFundamentalRatioBridge

/-- Theorem 1: Universal all-N ≥ 2 Casimir ratio sandwich 2 < 2 N^2 / (N^2 - 1) ≤ 8/3! -/
theorem sun_casimir_ratio_sandwich_all_n (N : Nat) (hN : 2 ≤ N) :
    2 * (N * N - 1) < 2 * (N * N) ∧
    3 * (2 * (N * N)) ≤ 8 * (N * N - 1) := by
  have h4 : 4 ≤ N * N := Nat.mul_le_mul hN hN
  omega

/-- Theorem 2: Universal strict monotonicity R(N+1) < R(N) for EVERY N ≥ 2! -/
theorem sun_casimir_ratio_strictly_decreasing_all_n (N : Nat) (hN : 2 ≤ N) :
    2 * ((N + 1) * (N + 1)) * (N * N - 1) < 2 * (N * N) * ((N + 1) * (N + 1) - 1) := by
  have h4 : 4 ≤ N * N := Nat.mul_le_mul hN hN
  have h1 : 1 ≤ N * N := by omega
  have h2 : 1 ≤ (N + 1) * (N + 1) := Nat.mul_le_mul (show 1 ≤ N + 1 by omega) (show 1 ≤ N + 1 by omega)
  have hsub1 : N * N - 1 + 1 = N * N := Nat.sub_add_cancel h1
  have hsub2 : (N + 1) * (N + 1) - 1 + 1 = (N + 1) * (N + 1) := Nat.sub_add_cancel h2
  have hd : 2 * (N * N) * ((N + 1) * (N + 1) - 1) =
      2 * ((N + 1) * (N + 1)) * (N * N - 1) + 4 * N + 2 := by grind
  omega

/-- Theorem 3: Exact SU(2..6) Casimir scaling ratios 8/3 > 9/4 > 32/15 > 25/12 > 72/35 > 2 (0 axioms)! -/
theorem sun_casimir_ratio_su2_to_su6_chain :
    (8 * 4 > 9 * 3) ∧
    (9 * 15 > 32 * 4) ∧
    (32 * 12 > 25 * 15) ∧
    (25 * 35 > 72 * 12) ∧
    (72 > 2 * 35) := by
  decide

end D4DiscreteDiscrete4DSUNCasimirScalingAdjointFundamentalRatioBridge
