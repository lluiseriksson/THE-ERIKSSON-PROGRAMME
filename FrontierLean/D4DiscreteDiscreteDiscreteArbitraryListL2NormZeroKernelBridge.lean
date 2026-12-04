/-
  D4DiscreteDiscreteDiscreteArbitraryListL2NormZeroKernelBridge.lean
  Constructive Flagship Bridge #749 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length Hilbert L^2 Positive-Definiteness Theorem on List Int:
  - Universal non-negativity: 0 ≤ sumSqL xs  ∀ xs : List Int!
  - UNIVERSAL ZERO-KERNEL EQUIVALENCE: sumSqL xs = 0 ↔ (∀ x ∈ xs, x = 0)  ∀ xs : List Int!
  - Exact append additivity: sumSqL (xs ++ ys) = sumSqL xs + sumSqL ys  ∀ xs, ys : List Int!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListL2NormZeroKernelBridge

def sumSqL : List Int → Int
  | [] => 0
  | x :: rest => x * x + sumSqL rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

private theorem sq_eq_zero_iff (t : Int) : t * t = 0 ↔ t = 0 := by
  constructor
  · intro h
    by_cases hp : 0 < t
    · have : 0 < t * t := Int.mul_pos hp hp; omega
    · by_cases hn : t < 0
      · have : 0 < (-t) * (-t) := Int.mul_pos (by omega) (by omega); grind
      · omega
  · intro h; subst h; decide

/-- Theorem 1: Universal arbitrary-length sum-of-squares non-negativity 0 ≤ sumSqL xs! -/
theorem arbitrary_list_sum_sq_nonneg (xs : List Int) : 0 ≤ sumSqL xs := by
  induction xs with
  | nil => decide
  | cons x rest ih => simp only [sumSqL]; have hx := sq_nonneg x; omega

/-- Theorem 2: UNIVERSAL POSITIVE-DEFINITENESS ZERO-KERNEL sumSqL xs = 0 ↔ (∀ x ∈ xs, x = 0)! -/
theorem arbitrary_list_l2_zero_kernel_iff (xs : List Int) :
    sumSqL xs = 0 ↔ ∀ x, x ∈ xs → x = 0 := by
  induction xs with
  | nil =>
    constructor
    · intro _ x hx; cases hx
    · intro _; decide
  | cons a rest ih =>
    simp only [sumSqL]
    constructor
    · intro h x hx
      have ha := sq_nonneg a
      have hr := arbitrary_list_sum_sq_nonneg rest
      have ha0 : a * a = 0 := by omega
      have hr0 : sumSqL rest = 0 := by omega
      have haz : a = 0 := (sq_eq_zero_iff a).mp ha0
      cases hx with
      | head => exact haz
      | tail _ hmem => exact (ih.mp hr0) x hmem
    · intro hall
      have haz : a = 0 := hall a (List.Mem.head rest)
      have hr0 : sumSqL rest = 0 := ih.mpr (fun y hy => hall y (List.Mem.tail a hy))
      rw [haz, hr0]; decide

/-- Theorem 3: Universal append additivity sumSqL (xs ++ ys) = sumSqL xs + sumSqL ys! -/
theorem arbitrary_list_sum_sq_append (xs ys : List Int) :
    sumSqL (xs ++ ys) = sumSqL xs + sumSqL ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumSqL]; omega
  | cons x rest ih => simp only [List.cons_append, sumSqL]; omega

end D4DiscreteDiscreteDiscreteArbitraryListL2NormZeroKernelBridge
