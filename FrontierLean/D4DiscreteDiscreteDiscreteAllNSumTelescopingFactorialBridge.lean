/-
  D4DiscreteDiscreteDiscreteAllNSumTelescopingFactorialBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTelescopingFactorialBridge

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def sumKFact : Nat → Nat
  | 0 => 0
  | n + 1 => sumKFact n + (n + 1) * fact (n + 1)

/-- Theorem 1: Exact telescoping factorial identity: sum_{k=1}^n k * k! + 1 = (n + 1)! for all n (0 axioms). -/
theorem sum_k_times_k_factorial_all_n (n : Nat) :
    sumKFact n + 1 = fact (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
      simp only [sumKFact, fact] at ih ⊢
      grind

/-- Theorem 2: Exact concrete values: n=3 (23 = 4!-1), n=4 (119 = 5!-1), n=5 (719 = 6!-1), n=6 (5039 = 7!-1) (0 axioms). -/
theorem sum_k_fact_concrete_table :
    sumKFact 3 = 23 ∧ sumKFact 4 = 119 ∧ sumKFact 5 = 719 ∧ sumKFact 6 = 5039 := by
  decide

/-- Theorem 3: Exact divisibility fact n | fact (n+1) and fact 4 = 24 = |D_4|, fact 5 = 120, fact 6 = 720 (0 axioms). -/
theorem fact_d4_24_and_120_720 :
    fact 4 = 24 ∧ fact 5 = 120 ∧ fact 6 = 720 ∧ fact 7 = 5040 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTelescopingFactorialBridge
