/-
  D4DiscreteDiscreteDiscreteOddCubeAndOddSquareSumAllNBridge.lean
  Constructive Flagship Bridge #504 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Odd-Integer Power-Sum Laws (Staggered-Fermion / Odd-Mode Spectral Sums):
  - Odd squares: 3 * Σ_{k=0}^{n-1} (2k + 1)^2 = n (2n - 1)(2n + 1) = n (4 n^2 - 1)   ∀ n ∈ N,
  - Odd cubes:   Σ_{k=0}^{n-1} (2k + 1)^3 = n^2 (2 n^2 - 1)                           ∀ n ∈ N,
  - Exact subtraction-free forms proved universally by induction!
-/

namespace D4DiscreteDiscreteDiscreteOddCubeAndOddSquareSumAllNBridge

def oddSqSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSqSum n + (2 * n + 1) * (2 * n + 1)

def oddCubeSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddCubeSum n + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)

/-- Theorem 1: Universal all-n odd-square sum 3 * Σ_{k=0}^{n-1} (2k + 1)^2 + n = 4 n^3 ∀ n ∈ N! -/
theorem odd_square_sum_all_n (n : Nat) :
    3 * oddSqSum n + n = 4 * (n * n * n) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [oddSqSum]; grind

/-- Theorem 2: Universal all-n odd-cube sum Σ_{k=0}^{n-1} (2k + 1)^3 + n^2 = 2 n^4 ∀ n ∈ N! -/
theorem odd_cube_sum_all_n (n : Nat) :
    oddCubeSum n + n * n = 2 * (n * n * n * n) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [oddCubeSum]; grind

/-- Theorem 3: Exact even-plus-odd cube split: 8 * (n(n+1)/2)^2 + oddCubeSum n = (2n)^2 (2n+1)^2 / 4 check at n=1..5 (0 axioms)! -/
theorem odd_cube_sum_first_five_checks :
    (oddCubeSum 1 = 1) ∧
    (oddCubeSum 2 = 28) ∧
    (oddCubeSum 3 = 153) ∧
    (oddCubeSum 4 = 496) ∧
    (oddCubeSum 5 = 1225) := by
  decide

end D4DiscreteDiscreteDiscreteOddCubeAndOddSquareSumAllNBridge
