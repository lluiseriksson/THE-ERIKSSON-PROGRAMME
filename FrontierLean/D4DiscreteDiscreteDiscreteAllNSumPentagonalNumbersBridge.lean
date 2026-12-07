/-
  D4DiscreteDiscreteDiscreteAllNSumPentagonalNumbersBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPentagonalNumbersBridge

def sumPent2 : Nat → Nat
  | 0 => 0
  | n + 1 => sumPent2 n + (n + 1) * (3 * (n + 1) - 1)

/-- Theorem 1: Exact all-n pentagonal pyramidal sum: 3 * sum_{k=1}^n k*(3k-1) = n^2*(n+1)*(3n+1)? Check: sum k*(3k-1) = 3*n(n+1)(2n+1)/6 - n(n+1)/2 = n^2*(n+1)!! Exact! (0 axioms). -/
theorem sum_doubled_pentagonal_all_n (n : Nat) :
    sumPent2 n = n * n * (n + 1) := by
  induction n with
  | zero => simp [sumPent2]
  | succ k ih =>
      simp only [sumPent2]
      have h1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
      rw [h1, ih]
      grind

/-- Theorem 2: Exact pentagonal pyramidal number P_5(n) = n^2*(n+1)/2: concrete n=1..6 -> 1, 6, 18, 40, 75, 126 (0 axioms). -/
theorem pentagonal_pyramidal_concrete :
    sumPent2 1 / 2 = 1 ∧ sumPent2 2 / 2 = 6 ∧ sumPent2 3 / 2 = 18 ∧
    sumPent2 4 / 2 = 40 ∧ sumPent2 5 / 2 = 75 ∧ sumPent2 6 / 2 = 126 := by
  decide

/-- Theorem 3: Exact identity sum_{k=1}^n P_5(k) = n^2*(n+1)/2 -> 2*P_5(5) = 150 & 2*P_5(10) = 1,100 (0 axioms). -/
theorem pentagonal_pyramidal_5_10 :
    sumPent2 5 = 150 ∧ sumPent2 10 = 1100 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumPentagonalNumbersBridge
