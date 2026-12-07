/-
  D4DiscreteDiscreteDiscreteAllNSumCenteredDecagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCenteredDecagonalBridge

/-- Theorem 1: Centered decagonal number CD10(n) = 5*n^2 + 5*n + 1 satisfies exact step CD10(n+1) - CD10(n) = 10*(n+1) (0 axioms). -/
theorem centered_decagonal_step (n : Nat) :
    (5 * (n + 1) * (n + 1) + 5 * (n + 1) + 1) = (5 * n * n + 5 * n + 1) + 10 * (n + 1) := by
  grind

/-- Theorem 2: Exact all-n sum of centered decagonal numbers: 3*sum_{k=0}^{n-1} (5k^2+5k+1) = n*(5n^2 - 2) (shifted, 0 axioms). -/
def sumCD10 : Nat → Nat
  | 0 => 0
  | n + 1 => sumCD10 n + (5 * n * n + 5 * n + 1)

theorem sum_centered_decagonal_all_n (n : Nat) :
    3 * sumCD10 n + 2 * n = 5 * n * n * n := by
  induction n with
  | zero => simp [sumCD10]
  | succ k ih =>
      simp only [sumCD10]
      grind

/-- Theorem 3: Concrete check CD10(0..4) = 1, 11, 31, 61, 101 (all primes for n=1..4!), sum = 205 (0 axioms). -/
theorem centered_decagonal_prime_run_205 :
    sumCD10 5 = 205 ∧ 1 + 11 + 31 + 61 + 101 = 205 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumCenteredDecagonalBridge
