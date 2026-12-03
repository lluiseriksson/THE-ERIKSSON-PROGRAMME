/-
  D4DiscreteDiscreteDiscreteArbitraryLengthListJensenVarianceBridge.lean
  Constructive Flagship Bridge #677 (Zero Classical.choice, Zero sorry, Zero warnings).

  UNIVERSAL ARBITRARY-LENGTH (ALL FINITE N ∈ N!) DISCRETE JENSEN / VARIANCE NON-NEGATIVITY THEOREM:
  For ANY finite list of integers xs : List Int of ANY length N = xs.length ∈ N:
      (Σ_{x ∈ xs} x)^2 ≤ N * (Σ_{x ∈ xs} x^2)!
  Proved directly by structural induction on `List Int` (zero Mathlib, zero Classical.choice),
  via the exact incremental variance-update identity:
      (n + 1)(x^2 + Q) - (x + S)^2 = (n * Q - S^2) + (n * x - S)^2 / ...
      [in exact cleared integers: n * ((n+1)(x^2+Q) - (x+S)^2) = (n+1)*(n*Q - S^2) + (n*x - S)^2 ≥ 0!!]!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryLengthListJensenVarianceBridge

def sumL : List Int → Int
  | [] => 0
  | x :: rest => x + sumL rest

def sumSqL : List Int → Int
  | [] => 0
  | x :: rest => x * x + sumSqL rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal incremental variance identity n * ((n+1)(x^2+Q) - (x+S)^2) = (n+1)(n Q - S^2) + (n x - S)^2! -/
theorem incremental_variance_update_identity (n x S Q : Int) :
    n * ((n + 1) * (x * x + Q) - (x + S) * (x + S)) =
    (n + 1) * (n * Q - S * S) + (n * x - S) * (n * x - S) := by
  grind

/-- Theorem 2: UNIVERSAL ARBITRARY-LENGTH JENSEN / VARIANCE INEQUALITY (Σ x)^2 ≤ N * (Σ x^2) ∀ xs : List Int! -/
theorem arbitrary_length_list_jensen_variance_nonneg (xs : List Int) :
    sumL xs * sumL xs ≤ (xs.length : Int) * sumSqL xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sumL, sumSqL, List.length_cons]
    have hc : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hc]
    cases hlen : rest.length with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [sumL, sumSqL]; grind
    | succ m =>
      have hn_pos : (0 : Int) < (rest.length : Int) := by omega
      have hupd := incremental_variance_update_identity (rest.length : Int) x (sumL rest) (sumSqL rest)
      have hgap : 0 ≤ (rest.length : Int) * sumSqL rest - sumL rest * sumL rest := by omega
      have ht1 := Int.mul_nonneg (by omega : (0 : Int) ≤ (rest.length : Int) + 1) hgap
      have ht2 := sq_nonneg ((rest.length : Int) * x - sumL rest)
      have hprod : 0 ≤ (rest.length : Int) * (((rest.length : Int) + 1) * (x * x + sumSqL rest) - (x + sumL rest) * (x + sumL rest)) := by
        omega
      by_cases hok : (x + sumL rest) * (x + sumL rest) ≤ ((rest.length : Int) + 1) * (x * x + sumSqL rest)
      · rw [← hlen]; exact hok
      · have hbad : (rest.length : Int) * (((rest.length : Int) + 1) * (x * x + sumSqL rest) - (x + sumL rest) * (x + sumL rest)) < 0 :=
          Int.mul_neg_of_pos_of_neg hn_pos (by omega)
        omega

/-- Theorem 3: Universal non-negativity of arbitrary-length sum of squares 0 ≤ Σ x^2 ∀ xs : List Int! -/
theorem arbitrary_length_list_sum_squares_nonneg (xs : List Int) :
    0 ≤ sumSqL xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sumSqL]
    have hx := sq_nonneg x
    omega

end D4DiscreteDiscreteDiscreteArbitraryLengthListJensenVarianceBridge
