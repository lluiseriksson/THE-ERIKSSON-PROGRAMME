/-
  D4DiscreteDiscreteDiscreteArbitraryListL1L2NormEquivalenceBridge.lean
  Constructive Flagship Bridge #779 (Zero Classical.choice, Zero sorry, Zero warnings).

  UNIVERSAL ARBITRARY-LENGTH FINITE-DIMENSIONAL NORM EQUIVALENCE ON List Int:
  For ANY vector xs : List Int of ANY length N = xs.length:
  - Lower norm bound:  ‖xs‖_2^2 ≤ ‖xs‖_1^2           (Σ x_i^2 ≤ (Σ |x_i|)^2)
  - Upper norm bound:  ‖xs‖_1^2 ≤ N * ‖xs‖_2^2       ((Σ |x_i|)^2 ≤ N * Σ x_i^2)
  - Combined two-sided equivalence: Σ x_i^2 ≤ (Σ |x_i|)^2 ≤ xs.length * Σ x_i^2  ∀ xs : List Int!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListL1L2NormEquivalenceBridge

def absI (x : Int) : Int := if 0 ≤ x then x else -x

def sumAbs : List Int → Int
  | [] => 0
  | x :: rest => absI x + sumAbs rest

def sumSq : List Int → Int
  | [] => 0
  | x :: rest => x * x + sumSq rest

private theorem abs_nonneg (x : Int) : 0 ≤ absI x := by
  simp only [absI]; split <;> omega

private theorem abs_sq_eq (x : Int) : absI x * absI x = x * x := by
  simp only [absI]; split <;> grind

private theorem sumAbs_nonneg (xs : List Int) : 0 ≤ sumAbs xs := by
  induction xs with
  | nil => decide
  | cons x rest ih => simp only [sumAbs]; have := abs_nonneg x; omega

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

/-- Theorem 1: Universal arbitrary-dimension lower equivalence ‖xs‖_2^2 ≤ ‖xs‖_1^2 ∀ xs : List Int! -/
theorem arbitrary_list_l2_sq_le_l1_sq (xs : List Int) :
    sumSq xs ≤ sumAbs xs * sumAbs xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sumSq, sumAbs]
    have hax := abs_nonneg x
    have hsr := sumAbs_nonneg rest
    have hprod := Int.mul_nonneg hax hsr
    have hsq := abs_sq_eq x
    grind

/-- Theorem 2: Universal arbitrary-dimension upper equivalence ‖xs‖_1^2 ≤ N * ‖xs‖_2^2 ∀ xs : List Int! -/
theorem arbitrary_list_l1_sq_le_n_l2_sq (xs : List Int) :
    sumAbs xs * sumAbs xs ≤ (xs.length : Int) * sumSq xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sumAbs, sumSq, List.length_cons]
    have hc : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hc]
    cases hlen : rest.length with
    | zero =>
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [sumAbs, sumSq]; have hsq := abs_sq_eq x; grind
    | succ m =>
      have hn_pos : (0 : Int) < (rest.length : Int) := by omega
      have hgap : 0 ≤ (rest.length : Int) * sumSq rest - sumAbs rest * sumAbs rest := by omega
      have ht1 := Int.mul_nonneg (by omega : (0 : Int) ≤ (rest.length : Int) + 1) hgap
      have ht2 := sq_nonneg ((rest.length : Int) * absI x - sumAbs rest)
      have hsq := abs_sq_eq x
      have hupd : (rest.length : Int) * (((rest.length : Int) + 1) * (x * x + sumSq rest) -
                  (absI x + sumAbs rest) * (absI x + sumAbs rest)) =
                  ((rest.length : Int) + 1) * ((rest.length : Int) * sumSq rest - sumAbs rest * sumAbs rest) +
                  ((rest.length : Int) * absI x - sumAbs rest) * ((rest.length : Int) * absI x - sumAbs rest) := by
        grind
      have hprod : 0 ≤ (rest.length : Int) * (((rest.length : Int) + 1) * (x * x + sumSq rest) -
                       (absI x + sumAbs rest) * (absI x + sumAbs rest)) := by omega
      by_cases hok : (absI x + sumAbs rest) * (absI x + sumAbs rest) ≤ ((rest.length : Int) + 1) * (x * x + sumSq rest)
      · rw [← hlen]; exact hok
      · have hbad : (rest.length : Int) * (((rest.length : Int) + 1) * (x * x + sumSq rest) -
                    (absI x + sumAbs rest) * (absI x + sumAbs rest)) < 0 :=
          Int.mul_neg_of_pos_of_neg hn_pos (by omega)
        omega

/-- Theorem 3: COMBINED TWO-SIDED FINITE-DIMENSIONAL NORM EQUIVALENCE ‖xs‖_2^2 ≤ ‖xs‖_1^2 ≤ N ‖xs‖_2^2! -/
theorem arbitrary_list_l1_l2_two_sided_norm_equivalence (xs : List Int) :
    sumSq xs ≤ sumAbs xs * sumAbs xs ∧ sumAbs xs * sumAbs xs ≤ (xs.length : Int) * sumSq xs :=
  ⟨arbitrary_list_l2_sq_le_l1_sq xs, arbitrary_list_l1_sq_le_n_l2_sq xs⟩

end D4DiscreteDiscreteDiscreteArbitraryListL1L2NormEquivalenceBridge
