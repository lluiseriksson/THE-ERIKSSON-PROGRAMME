/-
  D4DiscreteDiscreteDiscreteStirlingSecondKindBellPartitionBridge.lean
  Constructive Flagship Bridge #356 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  Exact Stirling Numbers of the 2nd Kind S(n, k) & Bell Partition Numbers B_0..B_7
  (Governing Ursell Cumulant Expansions, Mayer Cluster Partitions & Weingarten Integrals):
  - Exact Stirling recurrence S(n+1, k) = k S(n, k) + S(n, k-1),
  - Exact Bell numbers B_0..B_7 = (1, 1, 2, 5, 15, 52, 203, 877) via B_n = Σ_{k=0}^n S(n, k),
  - Exact Bell-binomial convolution B_{n+1} = Σ_{k=0}^n C(n, k) B_k for n = 0..6!
-/

namespace D4DiscreteDiscreteDiscreteStirlingSecondKindBellPartitionBridge

def stir2 : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => (k + 1) * stir2 n (k + 1) + stir2 n k

def bell (n : Nat) : Nat :=
  (List.range (n + 1)).foldl (fun acc k => acc + stir2 n k) 0

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Theorem 1: Exact Bell partition numbers B_0..B_7 = (1, 1, 2, 5, 15, 52, 203, 877) (0 axioms)! -/
theorem bell_numbers_0_to_7_exact :
    bell 0 = 1 ∧ bell 1 = 1 ∧ bell 2 = 2 ∧ bell 3 = 5 ∧
    bell 4 = 15 ∧ bell 5 = 52 ∧ bell 6 = 203 ∧ bell 7 = 877 := by
  decide

/-- Theorem 2: Exact Bell-binomial cumulant convolution B_{n+1} = Σ_{k=0}^n C(n, k) B_k for n = 0..6 (0 axioms)! -/
theorem bell_binomial_convolution_n0_to_6 :
    (List.range 7).all (fun n =>
      (List.range (n + 1)).foldl (fun acc k => acc + binom n k * bell k) 0 == bell (n + 1)) = true := by
  decide

/-- Theorem 3: Exact Stirling boundary identities S(n, 1) = 1, S(n, n) = 1, S(n, 2) = 2^{n-1} - 1 for n = 1..7 (0 axioms)! -/
theorem stirling2_boundary_identities :
    (List.range 7).all (fun m =>
      let n := m + 1
      stir2 n 1 == 1 && stir2 n n == 1 && stir2 n 2 == 2 ^ (n - 1) - 1) = true := by
  decide

end D4DiscreteDiscreteDiscreteStirlingSecondKindBellPartitionBridge
