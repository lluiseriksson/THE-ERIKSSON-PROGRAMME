/-
  D4DiscreteCasimirSU4SU5SU6HierarchyBridge.lean
  Constructive Flagship Bridge #225 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact universal all-rank SU(N) Adjoint-to-Fundamental Casimir Ratio:
    R(N) := C_2(adj) / C_2(fund) = 2 N^2 / (N^2 - 1)   for ALL N >= 2!
  - Exact uniform two-sided bound: 2 < R(N) <= 8 / 3 for ALL N >= 2,
  - Exact strict monotonic decrease toward the large-N planar limit 2: R(N + 1) < R(N) ∀ N >= 2,
  - Exact Casimir-scaling adjoint-to-fundamental string-tension ratios:
    SU(2): 8/3, SU(3): 9/4, SU(4): 32/15, SU(5): 25/12, SU(6): 72/35!
-/

namespace D4DiscreteCasimirSU4SU5SU6HierarchyBridge

/-- Theorem 1: Exact uniform two-sided bracket 2 < 2 N^2 / (N^2 - 1) <= 8/3 for ALL N >= 2
    (cleared positive denominators N^2 - 1 >= 3):
      2 * (N^2 - 1) < 2 * N^2   AND   3 * (2 * N^2) <= 8 * (N^2 - 1)! -/
theorem suN_adj_fund_casimir_ratio_uniform_bracket (N : Int) (hN : 2 ≤ N) :
    (3 ≤ N * N - 1) ∧
    (2 * (N * N - 1) < 2 * (N * N)) ∧
    (3 * (2 * (N * N)) ≤ 8 * (N * N - 1)) := by
  have hsq : 4 ≤ N * N := by
    have h1 : 0 ≤ (N - 2) * (N + 2) := Int.mul_nonneg (by omega) (by omega)
    simp only [Int.mul_add, Int.sub_mul] at h1
    rw [Int.mul_comm 2 N] at h1
    omega
  exact ⟨by omega, by omega, by omega⟩

/-- Theorem 2: Exact strict monotonic decrease R(N + 1) < R(N) toward large-N limit 2:
    cleared denominator:
      2 (N + 1)^2 * (N^2 - 1) < 2 N^2 * ((N + 1)^2 - 1)
    with exact positive gap 2 * (2 N + 1) > 0 for ALL N >= 2! -/
theorem suN_adj_fund_casimir_ratio_strictly_decreasing (N : Int) (hN : 2 ≤ N) :
    (2 * (N * N) * ((N + 1) * (N + 1) - 1) - 2 * ((N + 1) * (N + 1)) * (N * N - 1) =
      2 * (2 * N + 1)) ∧
    (2 * ((N + 1) * (N + 1)) * (N * N - 1) < 2 * (N * N) * ((N + 1) * (N + 1) - 1)) := by
  have hid : 2 * (N * N) * ((N + 1) * (N + 1) - 1) - 2 * ((N + 1) * (N + 1)) * (N * N - 1) =
      2 * (2 * N + 1) := by
    have hcomm : 2 * (N * N) * ((N + 1) * (N + 1)) = 2 * ((N + 1) * (N + 1)) * (N * N) := by
      rw [Int.mul_assoc 2 (N * N), Int.mul_comm (N * N) ((N + 1) * (N + 1)), ← Int.mul_assoc]
    simp only [Int.mul_sub, Int.mul_one]
    rw [hcomm]
    simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one]
    omega
  exact ⟨hid, by omega⟩

/-- Theorem 3: Exact benchmark adjoint/fundamental Casimir ratios for SU(2) through SU(6):
    SU(2) = 8/3, SU(3) = 9/4, SU(4) = 32/15, SU(5) = 25/12, SU(6) = 72/35! -/
theorem suN_adj_fund_casimir_benchmark_table :
    (3 * (2 * 2 * 2) = 8 * (2 * 2 - 1)) ∧
    (4 * (2 * 3 * 3) = 9 * (3 * 3 - 1)) ∧
    (15 * (2 * 4 * 4) = 32 * (4 * 4 - 1)) ∧
    (12 * (2 * 5 * 5) = 25 * (5 * 5 - 1)) ∧
    (35 * (2 * 6 * 6) = 72 * (6 * 6 - 1)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 4: Exact large-N Casimir-ratio excess R(N) - 2 = 2 / (N^2 - 1) -> 0 as O(1 / N^2):
    2 * N^2 - 2 * (N^2 - 1) = 2 identically for ALL N : Int! -/
theorem suN_large_n_casimir_excess_exact (N : Int) :
    2 * (N * N) - 2 * (N * N - 1) = 2 := by
  omega

end D4DiscreteCasimirSU4SU5SU6HierarchyBridge
