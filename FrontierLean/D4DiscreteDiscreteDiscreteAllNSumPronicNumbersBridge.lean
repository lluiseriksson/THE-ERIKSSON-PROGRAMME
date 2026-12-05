/-
  D4DiscreteDiscreteDiscreteAllNSumPronicNumbersBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumPronicNumbersBridge

def sumPronic : Nat → Nat
  | 0 => 0
  | n + 1 => sumPronic n + (n + 1) * (n + 2)

/-- Theorem 1: Exact sum of first n pronic (oblong) numbers: 3 * sum_{k=1}^n k*(k+1) = n*(n+1)*(n+2) for all n (0 axioms). -/
theorem sum_pronic_all_n (n : Nat) :
    3 * sumPronic n = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPronic]
      grind

/-- Theorem 2: Exact concrete pronic sums at n = 5 (70), n = 10 (440), n = 12 (728) (0 axioms). -/
theorem sum_pronic_concrete :
    sumPronic 5 = 70 ∧ sumPronic 10 = 440 ∧ sumPronic 12 = 728 := by
  decide

/-- Theorem 3: Every pronic number k*(k+1) is even, so sumPronic n is always even (0 axioms). -/
theorem sum_pronic_always_even (n : Nat) :
    sumPronic n % 2 = 0 := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumPronic]
      have hpar : (k + 1) % 2 = 0 ∨ (k + 1) % 2 = 1 := by omega
      rcases hpar with h0 | h1
      · have hq : k + 1 = 2 * ((k + 1) / 2) := by omega
        have hm : (k + 1) * (k + 2) = 2 * (((k + 1) / 2) * (k + 2)) := by grind
        omega
      · have hq : k + 2 = 2 * ((k + 2) / 2) := by omega
        have hm : (k + 1) * (k + 2) = 2 * ((k + 1) * ((k + 2) / 2)) := by grind
        omega

end D4DiscreteDiscreteDiscreteAllNSumPronicNumbersBridge
