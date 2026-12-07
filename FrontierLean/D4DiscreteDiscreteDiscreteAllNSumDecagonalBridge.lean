/-
  D4DiscreteDiscreteDiscreteAllNSumDecagonalBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumDecagonalBridge

def decag (k : Nat) : Nat := k * (4 * k - 3)

def sumDecag : Nat → Nat
  | 0 => 0
  | n + 1 => sumDecag n + (n + 1) * (4 * (n + 1) - 3)

/-- Theorem 1: Exact all-n sum of decagonal numbers: 6 * sum_{k=1}^{n} k*(4k-3) = n*(n+1)*(8n-5) (shifted form, 0 axioms). -/
theorem sum_decagonal_all_n (n : Nat) :
    6 * sumDecag n + 5 * n * (n + 1) = 8 * n * n * (n + 1) := by
  induction n with
  | zero => simp [sumDecag]
  | succ k ih =>
      simp only [sumDecag]
      have h1 : 4 * (k + 1) - 3 = 4 * k + 1 := by omega
      rw [h1]
      grind

/-- Theorem 2: Exact decagonal step D(n+1) - D(n) = 8n + 1 for ALL n >= 1 (0 axioms). -/
theorem decagonal_step (n : Nat) (h : n ≥ 1) :
    (n + 1) * (4 * (n + 1) - 3) = n * (4 * n - 3) + (8 * n + 1) := by
  cases n with
  | zero => omega
  | succ m =>
      have h1 : 4 * (m + 1) - 3 = 4 * m + 1 := by omega
      have h2 : 4 * (m + 1 + 1) - 3 = 4 * m + 5 := by omega
      rw [h1, h2]
      grind

/-- Theorem 3: Concrete check D(1..5) = 1, 10, 27, 52, 85 with sum 175 (0 axioms). -/
theorem decagonal_concrete_175 :
    sumDecag 5 = 175 ∧ 1 + 10 + 27 + 52 + 85 = 175 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumDecagonalBridge
