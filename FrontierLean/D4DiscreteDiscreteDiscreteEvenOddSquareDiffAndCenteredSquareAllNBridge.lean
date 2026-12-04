/-
  D4DiscreteDiscreteDiscreteEvenOddSquareDiffAndCenteredSquareAllNBridge.lean
  Constructive Flagship Bridge #792 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Even-Odd Squared-Difference Pairing & Centered-Square Lattice Counts (Constructive Induction):
  - Even-odd square-difference sum: Σ_{k=0}^{n-1} ((2k + 2)^2 - (2k + 1)^2) = n * (2n + 1)  ∀ n ∈ N!
  - Centered square (2D Manhattan L^1 ball shell 4k): 1 + Σ_{k=1}^n 4k = n^2 + (n + 1)^2  ∀ n ∈ N!
  - 3D Octahedral number (3D L^1 ball count): 3 * Σ_{k=0}^n (k^2 + (k + 1)^2) = (n + 1) * (2*(n + 1)^2 + 1)!
-/

namespace D4DiscreteDiscreteDiscreteEvenOddSquareDiffAndCenteredSquareAllNBridge

def sumEvenOddDiff : Nat → Nat
  | 0 => 0
  | n + 1 => sumEvenOddDiff n + ((2 * n + 2) * (2 * n + 2) - (2 * n + 1) * (2 * n + 1))

def centeredSq : Nat → Nat
  | 0 => 1
  | n + 1 => centeredSq n + 4 * (n + 1)

def octNum : Nat → Nat
  | 0 => 1
  | n + 1 => octNum n + ((n + 1) * (n + 1) + (n + 2) * (n + 2))

/-- Theorem 1: Universal even-odd squared-difference sum = n * (2n + 1) ∀ n ∈ N! -/
theorem even_odd_square_diff_sum_all_n (n : Nat) :
    sumEvenOddDiff n = n * (2 * n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumEvenOddDiff]
    have hdiff : (2 * m + 2) * (2 * m + 2) - (2 * m + 1) * (2 * m + 1) = 4 * m + 3 := by grind
    rw [hdiff]; grind

/-- Theorem 2: Universal 2D L^1 Manhattan-ball centered square 1 + Σ 4k = n^2 + (n + 1)^2 ∀ n ∈ N! -/
theorem centered_square_manhattan_ball_all_n (n : Nat) :
    centeredSq n = n * n + (n + 1) * (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [centeredSq]; grind

/-- Theorem 3: Universal 3D L^1 octahedral ball count 3 * octNum(n) = (n+1)*(2*(n+1)^2 + 1) ∀ n ∈ N! -/
theorem octahedral_3d_manhattan_ball_all_n (n : Nat) :
    3 * octNum n = (n + 1) * (2 * (n + 1) * (n + 1) + 1) := by
  induction n with
  | zero => decide
  | succ m ih => simp only [octNum]; grind

end D4DiscreteDiscreteDiscreteEvenOddSquareDiffAndCenteredSquareAllNBridge
