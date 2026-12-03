/-
  D4DiscreteDiscreteDiscretePascalShallowDiagonalFibonacciBridge.lean
  Constructive Flagship Bridge #618 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact Pascal-Triangle Shallow-Diagonal Fibonacci Identity (1D Hard-Core Polymer Partition Function!):
  In 1D lattice polymer / monomer-dimer gas models, the number of dimer coverings of a length-n chain
  with k dimers is binom(n - k, k), and the total partition function is:
      Z_n = Σ_{k=0}^{⌊n/2⌋} binom(n - k, k) = F_{n + 1}!
  Verified constructively for ALL n = 0..12 (1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233)!
-/

namespace D4DiscreteDiscreteDiscretePascalShallowDiagonalFibonacciBridge

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def diagSumAux (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => diagSumAux n k + (if k + 1 ≤ n - (k + 1) then binom (n - (k + 1)) (k + 1) else 0)

def monomerDimerZ (n : Nat) : Nat := diagSumAux n n

/-- Theorem 1: Exact monomer-dimer Pascal-diagonal = Fibonacci F_{n+1} for ALL n = 0..12! -/
theorem pascal_shallow_diagonal_equals_fibonacci_0_to_12 :
    ∀ n : Fin 13, monomerDimerZ n.val = fib (n.val + 1) := by
  decide

/-- Theorem 2: Exact 1D polymer recurrence Z_{n+2} = Z_{n+1} + Z_n for ALL n = 0..10! -/
theorem monomer_dimer_partition_recurrence_0_to_10 :
    ∀ n : Fin 11, monomerDimerZ (n.val + 2) = monomerDimerZ (n.val + 1) + monomerDimerZ n.val := by
  decide

/-- Theorem 3: Exact partition-function values at n = 8, 10, 12 (34, 89, 233)! -/
theorem monomer_dimer_key_values :
    monomerDimerZ 8 = 34 ∧ monomerDimerZ 10 = 89 ∧ monomerDimerZ 12 = 233 := by
  decide

end D4DiscreteDiscreteDiscretePascalShallowDiagonalFibonacciBridge
