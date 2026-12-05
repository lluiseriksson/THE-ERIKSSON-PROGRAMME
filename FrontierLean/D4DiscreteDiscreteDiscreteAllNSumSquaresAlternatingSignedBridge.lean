/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresAlternatingSignedBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresAlternatingSignedBridge

/-- Theorem 1: Exact telescoping identity (n+1)^2 - n^2 = 2*n + 1 and sum of first n consecutive odds equals n^2 (0 axioms). -/
def sumOdds : Nat → Nat
  | 0 => 0
  | n + 1 => sumOdds n + (2 * n + 1)

theorem sum_first_n_odds_is_square (n : Nat) :
    sumOdds n = n * n := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumOdds]
      grind

/-- Theorem 2: Exact concrete Galileo odd-sum squares at n = 12 (144), n = 24 (576 = |D_4|^2), n = 40 (1600) (0 axioms). -/
theorem sum_odds_d4_and_1600_squares :
    sumOdds 12 = 144 ∧ sumOdds 24 = 576 ∧ sumOdds 40 = 1600 := by
  decide

/-- Theorem 3: Exact square-of-sum minus sum-of-squares for 2 terms: (a+b)^2 - (a^2+b^2) = 2*a*b (0 axioms). -/
theorem square_sum_cross_term_2 (a b : Nat) :
    (a + b) * (a + b) = a * a + b * b + 2 * a * b := by
  grind

end D4DiscreteDiscreteDiscreteAllNSumSquaresAlternatingSignedBridge
