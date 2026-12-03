/-
  D4DiscreteDiscreteDiscreteOddSquareAndHexagonalCubeAllNBridge.lean
  Constructive Flagship Bridge #444 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Telescoping Shell Sums (2D/3D/4D Lattice Volume Shell Counting):
  - 2D square shell sum:  Σ_{k=0}^{n-1} (2k + 1) = n^2                 ∀ n ∈ N,
  - 3D cubic shell sum:   Σ_{k=0}^{n-1} (3k^2 + 3k + 1) = n^3          ∀ n ∈ N,
  - 4D hypercubic shell:  Σ_{k=0}^{n-1} (4k^3 + 6k^2 + 4k + 1) = n^4   ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteOddSquareAndHexagonalCubeAllNBridge

def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

def hexSum : Nat → Nat
  | 0 => 0
  | n + 1 => hexSum n + (3 * n * n + 3 * n + 1)

def hyper4Sum : Nat → Nat
  | 0 => 0
  | n + 1 => hyper4Sum n + (4 * n * n * n + 6 * n * n + 4 * n + 1)

/-- Theorem 1: Universal 2D Galileo odd-number shell sum Σ_{k=0}^{n-1} (2k + 1) = n^2 ∀ n ∈ N! -/
theorem odd_shell_sum_equals_square_all_n (n : Nat) :
    oddSum n = n * n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [oddSum]; grind

/-- Theorem 2: Universal 3D centered-hexagonal shell sum Σ_{k=0}^{n-1} (3k^2 + 3k + 1) = n^3 ∀ n ∈ N! -/
theorem hex_shell_sum_equals_cube_all_n (n : Nat) :
    hexSum n = n * n * n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [hexSum]; grind

/-- Theorem 3: Universal 4D hypercubic shell sum Σ_{k=0}^{n-1} (4k^3 + 6k^2 + 4k + 1) = n^4 ∀ n ∈ N! -/
theorem hyper4_shell_sum_equals_fourth_power_all_n (n : Nat) :
    hyper4Sum n = n * n * n * n := by
  induction n with
  | zero => decide
  | succ m ih => simp only [hyper4Sum]; grind

end D4DiscreteDiscreteDiscreteOddSquareAndHexagonalCubeAllNBridge
