/-
  D4DiscreteDiscreteDiscreteArbitraryListParallelAxisVarianceMinBridge.lean
  Constructive Flagship Bridge #759 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length Parallel-Axis (Steiner / Huygens) Variance Minimum Theorem on List Int:
  For ANY sample xs : List Int (length N) and ANY reference point c ∈ Z:
  - Exact shifted-squares expansion: Σ (x_i - c)^2 = Σ x_i^2 - 2 c Σ x_i + N c^2!
  - EXACT PARALLEL-AXIS IDENTITY:
      N * Σ (x_i - c)^2 = (N * Σ x_i^2 - (Σ x_i)^2) + (Σ x_i - N * c)^2!
  - Universal mean-optimality inequality: N * Σ x_i^2 - (Σ x_i)^2 ≤ N * Σ (x_i - c)^2 ∀ c ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListParallelAxisVarianceMinBridge

def sumL : List Int → Int
  | [] => 0
  | x :: rest => x + sumL rest

def sumSqL : List Int → Int
  | [] => 0
  | x :: rest => x * x + sumSqL rest

def sumShiftSq (c : Int) : List Int → Int
  | [] => 0
  | x :: rest => (x - c) * (x - c) + sumShiftSq c rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal shifted-squares expansion Σ (x_i - c)^2 = Σ x_i^2 - 2 c Σ x_i + N c^2! -/
theorem arbitrary_list_shifted_squares_expansion (c : Int) (xs : List Int) :
    sumShiftSq c xs = sumSqL xs - 2 * c * sumL xs + (xs.length : Int) * c * c := by
  induction xs with
  | nil => simp only [sumShiftSq, sumSqL, sumL, List.length_nil]; grind
  | cons x rest ih =>
    simp only [sumShiftSq, sumSqL, sumL, List.length_cons]
    have hc : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hc]; grind

/-- Theorem 2: UNIVERSAL PARALLEL-AXIS / STEINER IDENTITY N * Σ(x-c)^2 = (N Σx^2 - (Σx)^2) + (Σx - Nc)^2! -/
theorem arbitrary_list_parallel_axis_steiner_identity (c : Int) (xs : List Int) :
    (xs.length : Int) * sumShiftSq c xs =
    ((xs.length : Int) * sumSqL xs - sumL xs * sumL xs) +
    (sumL xs - (xs.length : Int) * c) * (sumL xs - (xs.length : Int) * c) := by
  rw [arbitrary_list_shifted_squares_expansion c xs]; grind

/-- Theorem 3: UNIVERSAL MEAN-OPTIMALITY BOUND N Σ x^2 - (Σ x)^2 ≤ N Σ (x - c)^2 ∀ c ∈ Z, ∀ xs! -/
theorem arbitrary_list_variance_minimized_at_mean (c : Int) (xs : List Int) :
    (xs.length : Int) * sumSqL xs - sumL xs * sumL xs ≤ (xs.length : Int) * sumShiftSq c xs := by
  rw [arbitrary_list_parallel_axis_steiner_identity c xs]
  have h := sq_nonneg (sumL xs - (xs.length : Int) * c)
  omega

end D4DiscreteDiscreteDiscreteArbitraryListParallelAxisVarianceMinBridge
