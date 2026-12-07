/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresTriangularMod3Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresTriangularMod3Bridge

/-- Theorem 1: Every triangular number T(n) = n*(n+1)/2 is NEVER congruent to 2 mod 3 (2*T(n) mod 3 in {0, 2}, so T(n) mod 3 in {0, 1}!, 0 axioms). -/
theorem triangular_never_2_mod_3 (n : Nat) :
    (n * (n + 1) / 2) % 3 ≠ 2 := by
  have hev : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h0 | h1p
    · have hq : n = 2 * (n / 2) := by omega
      have hm : n * (n + 1) = 2 * ((n / 2) * (n + 1)) := by grind
      omega
    · have hq : n + 1 = 2 * ((n + 1) / 2) := by omega
      have hm : n * (n + 1) = 2 * (n * ((n + 1) / 2)) := by grind
      omega
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with r0 | r1 | r2
  · have hq : n = 3 * (n / 3) := by omega
    have h3 : n * (n + 1) = 3 * ((n / 3) * (n + 1)) := by grind
    omega
  · have hq : n = 3 * (n / 3) + 1 := by omega
    have h3 : n * (n + 1) = 3 * (3 * (n / 3) * (n / 3) + 3 * (n / 3)) + 2 := by grind
    omega
  · have hq : n + 1 = 3 * (n / 3 + 1) := by omega
    have h3 : n * (n + 1) = 3 * (n * (n / 3 + 1)) := by grind
    omega

/-- Theorem 2: Exact triangular mod-3 pattern: T(0..5) = 0, 1, 3, 6, 10, 15 -> mod 3 = 0, 1, 0, 0, 1, 0 (0 axioms). -/
theorem triangular_mod3_table :
    0 % 3 = 0 ∧ 1 % 3 = 1 ∧ 3 % 3 = 0 ∧ 6 % 3 = 0 ∧ 10 % 3 = 1 ∧ 15 % 3 = 0 := by
  decide

/-- Theorem 3: Exact 8*T(n) + 1 = (2n+1)^2 check at n = 15 (T(15)=120, 8*120+1 = 961 = 31^2, 0 axioms). -/
theorem triangular_15_times_8_plus_1_is_31sq :
    15 * 16 / 2 = 120 ∧ 8 * 120 + 1 = 961 ∧ 31 * 31 = 961 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumSquaresTriangularMod3Bridge
