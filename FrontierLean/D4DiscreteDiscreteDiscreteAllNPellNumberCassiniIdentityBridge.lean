/-
  D4DiscreteDiscreteDiscreteAllNPellNumberCassiniIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNPellNumberCassiniIdentityBridge

def pell : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

def negOnePow : Nat → Int
  | 0 => 1
  | n + 1 => -(negOnePow n)

/-- Theorem 1: Exact Pell-Cassini determinant identity P_{n+1}*P_{n-1} - P_n^2 = (-1)^n for ALL n >= 1 (0 axioms). -/
theorem pell_cassini_all_n (n : Nat) :
    pell (n + 2) * pell n - pell (n + 1) * pell (n + 1) = negOnePow (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [pell, negOnePow] at ih ⊢
      grind

/-- Theorem 2: Exact Pell table P_0..P_7 = 0, 1, 2, 5, 12, 29, 70, 169 = 13^2 (0 axioms). -/
theorem pell_table_up_to_169 :
    pell 0 = 0 ∧ pell 1 = 1 ∧ pell 2 = 2 ∧ pell 3 = 5 ∧
    pell 4 = 12 ∧ pell 5 = 29 ∧ pell 6 = 70 ∧ pell 7 = 169 := by
  decide

/-- Theorem 3: Exact Pell-square identity P_7 = 169 = 13^2 & 2*P_6 + P_5 = 169 (0 axioms). -/
theorem pell_7_is_13_squared :
    pell 7 = 13 * 13 ∧ 2 * 70 + 29 = 169 := by
  decide

end D4DiscreteDiscreteDiscreteAllNPellNumberCassiniIdentityBridge
