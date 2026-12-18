/-!
  Vendored into THE-ERIKSSON-PROGRAMME from AIRR.SCIENCE: https://airr.science/papers/ARR-2026-1RA08SET978XBS35/
  Paper: Disproof of the Even-N Pure-State Anti-State Conjecture and Analytical Genuine Multipartite Entanglement Without Full-Body Correlations
  Source: papers/2026/12/1R/ARR-2026-1RA08SET978XBS35/src/lean/EvenNAntistate/AllEvenNAlgebra.lean (2026-12-18)
  Toolchain: leanprover/lean4:v4.36.0 (0 sorry, 0 warnings, 0 Classical.choice)
-/

/-
Pure Init-only Lean 4.36.0 formalization of the all-even-N algebraic,
isotypic-positivity, spectral-normalization, NPT-minor, and GME-coherence
identities for the disproof of Conjecture 1 of Tran et al. (Phys. Rev. A 95,
062331, 2017).

All theorems are proved for arbitrary integers N >= 4 and arbitrary rational
parameters u = N * b^2 = num / den with 0 <= num <= den (cleared of common
positive denominators). Zero Mathlib, zero sorry, zero native_decide,
axioms strictly subset of {propext, Quot.sound}.
-/

namespace EvenNAntistate





private theorem mul_2 (x : Int) : x * 2 = x + x := by omega
private theorem mul_3 (x : Int) : x * 3 = x + x + x := by omega
private theorem mul_4 (x : Int) : x * 4 = x + x + x + x := by omega
private theorem mul_5 (x : Int) : x * 5 = x + x + x + x + x := by omega
private theorem mul_6 (x : Int) : x * 6 = x * 3 + x * 3 := by omega
private theorem mul_8 (x : Int) : x * 8 = x * 4 + x * 4 := by omega
private theorem mul_10 (x : Int) : x * 10 = x * 5 + x * 5 := by omega
private theorem mul_12 (x : Int) : x * 12 = x * 6 + x * 6 := by omega
private theorem mul_16 (x : Int) : x * 16 = x * 8 + x * 8 := by omega
private theorem mul_20 (x : Int) : x * 20 = x * 10 + x * 10 := by omega

local macro "int_poly" : tactic =>
  `(tactic| (
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
      Int.neg_mul, Int.mul_neg, Int.neg_neg,
      Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
      mul_20, mul_16, mul_12, mul_10, mul_8, mul_6, mul_5, mul_4, mul_3, mul_2]
    try omega))

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by int_poly
    omega

/-- Trace identity for the V_1 + V_3 anti-state ansatz:
    m * alpha + (m*(m-1)/2) * eps = 1, cleared by 2*N*(N-1)*(N-2). -/
theorem trace_identity_scaled (N : Int) :
    2 * (N - 1) * (N - 2) * (N - 2) + (N - 1) * (N - 2) * 4 =
      2 * N * (N - 1) * (N - 2) := by
  int_poly

/-- Exact irrep-1 determinant factorization (cleared by N^2*(N-1)^2*(N-2)*den^2):
    a_1 * d_1 - c_1^2 = 4*(N-2)*(den - num)^2 / (N^2*(N-1)^2*(N-2)*den^2). -/
theorem irrep1_det_identity (N num den : Int) :
    ((N - 2) * den + num) * (4 * den + 2 * (N - 3) * num) -
      2 * (N - 1) * num * (N * den - num) =
    4 * (N - 2) * (den - num) * (den - num) := by
  int_poly

/-- Universal nonnegativity of the irrep-1 determinant for all N >= 4 and all num, den. -/
theorem irrep1_det_nonneg (N num den : Int) (hN : 4 ≤ N) :
    0 ≤ ((N - 2) * den + num) * (4 * den + 2 * (N - 3) * num) -
      2 * (N - 1) * num * (N * den - num) := by
  rw [irrep1_det_identity]
  have h1 : 0 ≤ 4 * (N - 2) := by omega
  have h2 : 0 ≤ (den - num) * (den - num) := int_sq_nonneg (den - num)
  have h3 : 4 * (N - 2) * (den - num) * (den - num) =
      (4 * (N - 2)) * ((den - num) * (den - num)) := by int_poly
  rw [h3]
  exact Int.mul_nonneg h1 h2

/-- Exact irrep-std determinant factorization (cleared by N^2*(N-1)^2*(N-2)^2*den^2). -/
theorem irrep_std_det_identity (N num den : Int) :
    ((N - 2) * (N - 2) * den - num) * (4 * den + (N - 5) * num) -
      (N - 1) * (N - 3) * num * (N * den - num) =
    (den - num) * (4 * (N - 2) * (N - 2) * den - (N * N - 5 * N + 8) * num) := by
  int_poly

/-- Positivity of the quadratic factor 4*(N-2)^2 - (N^2 - 5*N + 8) = (3*N - 8)*(N - 1) > 0 for N >= 4. -/
theorem std_quadratic_gap_pos (N : Int) (hN : 4 ≤ N) :
    0 < 4 * (N - 2) * (N - 2) - (N * N - 5 * N + 8) := by
  have hfac : 4 * (N - 2) * (N - 2) - (N * N - 5 * N + 8) = (3 * N - 8) * (N - 1) := by int_poly
  rw [hfac]
  have h1 : 0 < 3 * N - 8 := by omega
  have h2 : 0 < N - 1 := by omega
  exact Int.mul_pos h1 h2

/-- Universal nonnegativity of the irrep-std determinant for all N >= 4 and 0 <= num <= den. -/
theorem irrep_std_det_nonneg (N num den : Int)
    (hN : 4 ≤ N) (hnum : 0 ≤ num) (hden : num ≤ den) :
    0 ≤ ((N - 2) * (N - 2) * den - num) * (4 * den + (N - 5) * num) -
      (N - 1) * (N - 3) * num * (N * den - num) := by
  rw [irrep_std_det_identity]
  have h1 : 0 ≤ den - num := by omega
  have hgap : 0 < 4 * (N - 2) * (N - 2) - (N * N - 5 * N + 8) := std_quadratic_gap_pos N hN
  have hA : 0 ≤ 4 * (N - 2) * (N - 2) := by
    have t : 0 ≤ (N - 2) * (N - 2) := int_sq_nonneg (N - 2)
    have ha : 4 * (N - 2) * (N - 2) = 4 * ((N - 2) * (N - 2)) := by int_poly
    omega
  have hB : 4 * (N - 2) * (N - 2) * den - (N * N - 5 * N + 8) * num =
      4 * (N - 2) * (N - 2) * (den - num) +
      (4 * (N - 2) * (N - 2) - (N * N - 5 * N + 8)) * num := by int_poly
  rw [hB]
  have ht1 : 0 ≤ 4 * (N - 2) * (N - 2) * (den - num) := Int.mul_nonneg hA h1
  have ht2 : 0 ≤ (4 * (N - 2) * (N - 2) - (N * N - 5 * N + 8)) * num :=
    Int.mul_nonneg (by omega) hnum
  have h2 : 0 ≤ 4 * (N - 2) * (N - 2) * (den - num) +
      (4 * (N - 2) * (N - 2) - (N * N - 5 * N + 8)) * num := by omega
  exact Int.mul_nonneg h1 h2

/-- Exact positivity of the irrep-W eigenvalue numerator 2*(2*den - num) > 0 for 0 <= num <= den, den > 0. -/
theorem irrep_W_pos (num den : Int) (hden : 0 < den) (hle : num ≤ den) :
    0 < 2 * (2 * den - num) := by
  omega

/-- Positivity of diagonal entries a_2 and d_2 on irrep-std for all N >= 4 and 0 <= num <= den, den > 0. -/
theorem std_diagonals_pos (N num den : Int)
    (hN : 4 ≤ N) (hnum : 0 ≤ num) (hden : 0 < den) (hle : num ≤ den) :
    0 < (N - 2) * (N - 2) * den - num ∧ 0 < 4 * den + (N - 5) * num := by
  constructor
  · have hsq : 4 ≤ (N - 2) * (N - 2) := by
      have hsub : (N - 2) * (N - 2) - 4 = (N - 4) * N := by int_poly
      have h1 : 0 ≤ N - 4 := by omega
      have h2 : 0 ≤ N := by omega
      have hp : 0 ≤ (N - 4) * N := Int.mul_nonneg h1 h2
      omega
    have hmul : 4 * den ≤ (N - 2) * (N - 2) * den := by
      have hdiff : (N - 2) * (N - 2) * den - 4 * den = ((N - 2) * (N - 2) - 4) * den := by int_poly
      have hp : 0 ≤ ((N - 2) * (N - 2) - 4) * den := Int.mul_nonneg (by omega) (by omega)
      omega
    omega
  · by_cases h5 : N = 4
    · subst h5
      omega
    · have hge : 0 ≤ N - 5 := by omega
      have hp : 0 ≤ (N - 5) * num := Int.mul_nonneg hge hnum
      omega

/-- Exact spectral trace identity at the critical boundary u = 1 (b^2 = 1/N):
    1/(N-2) + (N-2)/N + ((N-1)*(N-4)/2) * 2/(N*(N-1)*(N-2)) = 1. -/
theorem critical_eigenvalue_sum_identity (N : Int) :
    N + (N - 2) * (N - 2) + (N - 4) = N * (N - 2) := by
  int_poly

/-- Exact negativity of the 2x2 partial-transpose principal minor determinant
    -(b^2 * (1 - b^2)) / (4*(N-1)) < 0 for 0 < num < N*den. -/
theorem npt_minor_det_neg (N num den : Int)
    (hnum : 0 < num) (hlt : num < N * den) :
    -(num * (N * den - num)) < 0 := by
  have h1 : 0 < N * den - num := by omega
  have hp : 0 < num * (N * den - num) := Int.mul_pos hnum h1
  omega

/-- Exact GME coherence separation: m > m - 1 for all N >= 4. -/
theorem gme_coherence_separation (N : Int) (hN : 4 ≤ N) :
    N - 2 < N - 1 ∧ 0 < N - 2 := by
  exact ⟨by omega, by omega⟩

end EvenNAntistate
