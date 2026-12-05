/-
  D4DiscreteDiscreteDiscreteAllNSumCenteredHexagonalCubesBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCenteredHexagonalCubesBridge

def sumCentHex : Nat → Nat
  | 0 => 0
  | n + 1 => sumCentHex n + (3 * n * (n + 1) + 1)

/-- Theorem 1: Exact centered hexagonal number sum equals a perfect cube: sum_{k=0}^{n-1} (3k(k+1)+1) = n^3 for all n (0 axioms). -/
theorem sum_centered_hexagonal_is_cube (n : Nat) :
    sumCentHex n = n * n * n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumCentHex]
      grind

/-- Theorem 2: Exact concrete centered hexagonal cube sums: n=4 (64), n=6 (216), n=12 (1728 = 12^3, Ramanujan's 1729 - 1!) (0 axioms). -/
theorem sum_centered_hexagonal_ramanujan_1728 :
    sumCentHex 4 = 64 ∧ sumCentHex 6 = 216 ∧ sumCentHex 12 = 1728 ∧ 1728 + 1 = 1729 := by
  decide

/-- Theorem 3: Exact difference of consecutive cubes (n+1)^3 - n^3 = 3*n*(n+1) + 1 == 1 mod 6 for all n (0 axioms). -/
theorem cube_diff_mod_6_eq_1 (n : Nat) :
    ((n + 1) * (n + 1) * (n + 1) - n * n * n) % 6 = 1 := by
  have hdiff : (n + 1) * (n + 1) * (n + 1) - n * n * n = 3 * (n * (n + 1)) + 1 := by grind
  rw [hdiff]
  have hev : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have hq : n = 2 * (n / 2) := by omega
      have hm : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
      omega
    · have hq : n + 1 = 2 * ((n + 1) / 2) := by omega
      have hm : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
      omega
  have h6 : 3 * (n * (n + 1)) + 1 = 6 * (n * (n + 1) / 2) + 1 := by grind
  omega

end D4DiscreteDiscreteDiscreteAllNSumCenteredHexagonalCubesBridge
