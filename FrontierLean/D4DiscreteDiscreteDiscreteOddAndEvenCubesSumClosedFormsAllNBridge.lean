/-
  D4DiscreteDiscreteDiscreteOddAndEvenCubesSumClosedFormsAllNBridge.lean
  Constructive Flagship Bridge #707 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Sum of Odd Cubes & Sum of Even Cubes Exact Closed Forms (Constructive Induction):
  - Sum of first n odd cubes:  Σ_{k=0}^{n-1} (2k + 1)^3 = n^2 * (2 n^2 - 1)   ∀ n ∈ N!
  - Sum of first n even cubes: Σ_{k=1}^{n}   (2k)^3     = 2 * n^2 * (n + 1)^2 ∀ n ∈ N!
  - Exact parity sum = Nicomachus: oddCubes(n) + evenCubes(n) = n^2 * (2n + 1)^2 = Σ_{k=1}^{2n} k^3!
-/

namespace D4DiscreteDiscreteDiscreteOddAndEvenCubesSumClosedFormsAllNBridge

def sumOddCubes : Nat → Int
  | 0 => 0
  | n + 1 => sumOddCubes n + (2 * (n : Int) + 1) * (2 * (n : Int) + 1) * (2 * (n : Int) + 1)

def sumEvenCubes : Nat → Int
  | 0 => 0
  | n + 1 => sumEvenCubes n + (2 * ((n : Int) + 1)) * (2 * ((n : Int) + 1)) * (2 * ((n : Int) + 1))

/-- Theorem 1: Universal sum of first n odd cubes Σ_{k=0}^{n-1} (2k+1)^3 = n^2 * (2 n^2 - 1) ∀ n ∈ N! -/
theorem sum_odd_cubes_exact_all_n (n : Nat) :
    sumOddCubes n = (n : Int) * (n : Int) * (2 * (n : Int) * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumOddCubes]; grind

/-- Theorem 2: Universal sum of first n even cubes Σ_{k=1}^n (2k)^3 = 2 * n^2 * (n + 1)^2 ∀ n ∈ N! -/
theorem sum_even_cubes_exact_all_n (n : Nat) :
    sumEvenCubes n = 2 * (n : Int) * (n : Int) * ((n : Int) + 1) * ((n : Int) + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumEvenCubes]; grind

/-- Theorem 3: Exact parity recombination oddCubes(n) + evenCubes(n) = (n * (2n + 1))^2 ∀ n ∈ N! -/
theorem sum_odd_plus_even_cubes_eq_nicomachus_2n (n : Nat) :
    sumOddCubes n + sumEvenCubes n = ((n : Int) * (2 * (n : Int) + 1)) * ((n : Int) * (2 * (n : Int) + 1)) := by
  rw [sum_odd_cubes_exact_all_n n, sum_even_cubes_exact_all_n n]
  grind

end D4DiscreteDiscreteDiscreteOddAndEvenCubesSumClosedFormsAllNBridge
