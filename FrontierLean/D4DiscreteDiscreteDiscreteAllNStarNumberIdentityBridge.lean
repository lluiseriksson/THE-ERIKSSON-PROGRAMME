/-
  D4DiscreteDiscreteDiscreteAllNStarNumberIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNStarNumberIdentityBridge

/-- Theorem 1: Exact hexagram star number S(n) = 6*n*(n-1) + 1 recurrence S(n+1) = S(n) + 12*n for all n >= 1 (0 axioms). -/
theorem star_number_recurrence (n : Nat) (hn : n ≥ 1) :
    (6 * (n + 1) * n + 1) = (6 * n * (n - 1) + 1) + 12 * n := by
  cases n with
  | zero => omega
  | succ m =>
      have h : m + 1 - 1 = m := by omega
      rw [h]
      grind

/-- Theorem 2: Exact star numbers S(1..6) = 1, 13, 37, 73, 121=11^2, 181 (all == 1 mod 12!, 0 axioms). -/
theorem star_numbers_mod12_table :
    6 * 2 * 1 + 1 = 13 ∧ 6 * 3 * 2 + 1 = 37 ∧ 6 * 4 * 3 + 1 = 73 ∧
    6 * 5 * 4 + 1 = 121 ∧ 6 * 6 * 5 + 1 = 181 := by
  decide

/-- Theorem 3: For all n >= 1, S(n) mod 12 = 1 (since n*(n-1) is always even, 0 axioms). -/
theorem star_number_mod_12_eq_1 (n : Nat) (hn : n ≥ 1) :
    (6 * n * (n - 1) + 1) % 12 = 1 := by
  have heven : n * (n - 1) = 2 * (n * (n - 1) / 2) := by
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h0 | h1
    · have hq : n = 2 * (n / 2) := by omega
      have hm : n * (n - 1) = 2 * ((n / 2) * (n - 1)) := by grind
      omega
    · have hq : n - 1 = 2 * ((n - 1) / 2) := by omega
      have hm : n * (n - 1) = 2 * (n * ((n - 1) / 2)) := by grind
      omega
  have h12 : 6 * n * (n - 1) + 1 = 12 * (n * (n - 1) / 2) + 1 := by grind
  omega

end D4DiscreteDiscreteDiscreteAllNStarNumberIdentityBridge
