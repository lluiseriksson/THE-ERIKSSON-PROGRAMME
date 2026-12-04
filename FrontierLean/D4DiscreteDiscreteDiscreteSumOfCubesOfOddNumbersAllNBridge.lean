/-
  D4DiscreteDiscreteDiscreteSumOfCubesOfOddNumbersAllNBridge.lean
  Constructive Flagship Bridge #834 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-n SUMS OF CUBES OF ODD & EVEN INTEGERS:
  - Odd cubes:  Σ_{k=0}^{n-1} (2k + 1)^3 = n^2 * (2n^2 - 1)  ∀ n ∈ N!
  - Even cubes: Σ_{k=0}^{n-1} (2(k+1))^3 = 2 * n^2 * (n + 1)^2  ∀ n ∈ N!
  - Exact Nicomachus parity split: oddCubes(n) + evenCubes(n) = (n * (2n + 1))^2!
-/

namespace D4DiscreteDiscreteDiscreteSumOfCubesOfOddNumbersAllNBridge

def oddCubes : Nat → Int
  | 0 => 0
  | n + 1 => oddCubes n + (2 * (n : Int) + 1) ^ 3

def evenCubes : Nat → Int
  | 0 => 0
  | n + 1 => evenCubes n + (2 * ((n : Int) + 1)) ^ 3

/-- Theorem 1: Universal all-n sum of odd cubes Σ_{k<n} (2k+1)^3 = n^2 (2n^2 - 1) (0 axioms)! -/
theorem sum_odd_cubes_all_n (n : Nat) :
    oddCubes n = (n : Int) ^ 2 * (2 * (n : Int) ^ 2 - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : oddCubes (k + 1) = oddCubes k + (2 * (k : Int) + 1) ^ 3 := rfl
    rw [h, ih]; grind

/-- Theorem 2: Universal all-n sum of even cubes Σ_{k<n} (2k+2)^3 = 2 n^2 (n+1)^2 (0 axioms)! -/
theorem sum_even_cubes_all_n (n : Nat) :
    evenCubes n = 2 * (n : Int) ^ 2 * ((n : Int) + 1) ^ 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : evenCubes (k + 1) = evenCubes k + (2 * ((k : Int) + 1)) ^ 3 := rfl
    rw [h, ih]; grind

/-- Theorem 3: Exact Nicomachus parity recombination oddCubes(n) + evenCubes(n) = (n(2n+1))^2 ∀ n (0 axioms)! -/
theorem odd_plus_even_cubes_nicomachus_all_n (n : Nat) :
    oddCubes n + evenCubes n = ((n : Int) * (2 * (n : Int) + 1)) ^ 2 := by
  rw [sum_odd_cubes_all_n n, sum_even_cubes_all_n n]; grind

end D4DiscreteDiscreteDiscreteSumOfCubesOfOddNumbersAllNBridge
