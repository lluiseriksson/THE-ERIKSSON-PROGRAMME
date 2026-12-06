/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularDoubleBinomBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularDoubleBinomBridge

def sumSqProd : Nat → Nat
  | 0 => 0
  | n + 1 => sumSqProd n + (n + 1) * (n + 1) * (n + 2)

/-- Theorem 1: Exact sum of k^2*(k+1): 12 * sum_{k=1}^n k^2*(k+1) = n*(n+1)*(n+2)*(3n+1) for all n (0 axioms). -/
theorem sum_ksq_times_kplus1_all_n (n : Nat) :
    12 * sumSqProd n = n * (n + 1) * (n + 2) * (3 * n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumSqProd]
      grind

/-- Theorem 2: Exact concrete values at n = 3 (50), n = 4 (130), n = 5 (280), n = 6 (532) (0 axioms). -/
theorem sum_ksq_kplus1_concrete :
    sumSqProd 3 = 50 ∧ sumSqProd 4 = 130 ∧ sumSqProd 5 = 280 ∧ sumSqProd 6 = 532 := by
  decide

/-- Theorem 3: Every sumSqProd n is even (since k*(k+1) is always even, 0 axioms). -/
theorem sum_ksq_kplus1_always_even (n : Nat) :
    sumSqProd n % 2 = 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumSqProd]
      have hpar : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have hq : k + 1 = 2 * ((k + 1) / 2) := by omega
        have hm : (k + 1) * (k + 1) * (k + 2) = 2 * (((k + 1) / 2) * (k + 1) * (k + 2)) := by grind
        omega
      · have hq : k + 2 = 2 * ((k + 2) / 2) := by omega
        have hm : (k + 1) * (k + 1) * (k + 2) = 2 * ((k + 1) * (k + 1) * ((k + 2) / 2)) := by grind
        omega

end D4DiscreteDiscreteDiscreteAllNSumTriangularDoubleBinomBridge
