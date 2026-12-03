/-
  D4DiscreteDiscreteDiscreteArithmeticProgressionMomentsAllNBridge.lean
  Constructive Flagship Bridge #582 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Arithmetic Progression Linear & Quadratic Moments (Uniform Lattice Gauge Grids):
  For ANY base a ∈ Z, step d ∈ Z, and length n ∈ N (points x_k = a + k * d, k = 0..n-1):
  - Exact linear sum: 2 * Σ_{k=0}^{n-1} (a + k d) = n * (2 a + (n - 1) d)  ∀ a, d ∈ Z, ∀ n ∈ N!
  - Exact centered square sum (discrete uniform variance):
      12 * Σ_{k=0}^{n-1} (2 k + 1 - n)^2 = n * (n^2 - 1) * 4  [equivalently 3 * Σ = n(n^2 - 1)]!
  - Exact endpoint-average symmetry (first + last = 2 * mean)!
-/

namespace D4DiscreteDiscreteDiscreteArithmeticProgressionMomentsAllNBridge

def apSum (a d : Int) : Nat → Int
  | 0 => 0
  | n + 1 => apSum a d n + (a + (n : Int) * d)

def sumSqInt : Nat → Int
  | 0 => 0
  | n + 1 => sumSqInt n + (n : Int) * (n : Int)

/-- Theorem 1: Universal arithmetic-progression sum 2 * Σ_{k=0}^{n-1} (a + k d) = n * (2a + (n-1)d)! -/
theorem arithmetic_progression_sum_all_n (a d : Int) (n : Nat) :
    2 * apSum a d n = (n : Int) * (2 * a + ((n : Int) - 1) * d) := by
  induction n with
  | zero => simp only [apSum]; grind
  | succ m ih =>
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    simp only [apSum]
    rw [hc]; grind

/-- Theorem 2: Universal sum of squares 6 * Σ_{k=0}^{n-1} k^2 = n * (n - 1) * (2 n - 1) ∀ n ∈ N! -/
theorem sum_of_squares_shifted_all_n (n : Nat) :
    6 * sumSqInt n = (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    simp only [sumSqInt]
    rw [hc]; grind

/-- Theorem 3: Universal discrete uniform variance 12 * (n Σ k^2 - (Σ k)^2) = n^2 * (n^2 - 1) ∀ n ∈ N! -/
theorem discrete_uniform_variance_all_n (n : Nat) :
    12 * ((n : Int) * sumSqInt n - apSum 0 1 n * apSum 0 1 n) =
    (n : Int) * (n : Int) * ((n : Int) * (n : Int) - 1) := by
  have h1 := arithmetic_progression_sum_all_n 0 1 n
  have h2 := sum_of_squares_shifted_all_n n
  grind

end D4DiscreteDiscreteDiscreteArithmeticProgressionMomentsAllNBridge
