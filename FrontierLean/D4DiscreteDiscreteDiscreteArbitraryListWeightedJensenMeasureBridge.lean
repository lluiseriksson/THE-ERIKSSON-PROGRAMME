/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedJensenMeasureBridge.lean
  Constructive Flagship Bridge #789 (Zero Classical.choice, Zero sorry, Zero warnings).

  UNIVERSAL ARBITRARY-LENGTH WEIGHTED JENSEN / CAUCHY-SCHWARZ INEQUALITY FOR ANY NON-NEGATIVE MEASURE ON List:
  For ANY finite discrete measure ws : List (Int × Int) of pairs (w_i, x_i) with ALL weights w_i ≥ 0:
  - Exact incremental weighted-variance identity:
      W * ((W + w)*(Q + w x^2) - (S + w x)^2) = (W + w)*(W Q - S^2) + w * (W x - S)^2!
  - UNIVERSAL WEIGHTED JENSEN INEQUALITY:
      (∀ (w, x) ∈ ws, 0 ≤ w) → (Σ w_i x_i)^2 ≤ (Σ w_i) * (Σ w_i x_i^2)!
  (Directly generalizes Bridge #677 unweighted Jensen to arbitrary discrete Gibbs / Boltzmann probability weights!)
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedJensenMeasureBridge

def sumW : List (Int × Int) → Int
  | [] => 0
  | (w, _) :: rest => w + sumW rest

def sumWX : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => w * x + sumWX rest

def sumWX2 : List (Int × Int) → Int
  | [] => 0
  | (w, x) :: rest => w * x * x + sumWX2 rest

private theorem sq_nonneg (t : Int) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -t) (by omega : 0 ≤ -t); grind

private theorem sumW_nonneg (ws : List (Int × Int)) (hw : ∀ p, p ∈ ws → 0 ≤ p.1) : 0 ≤ sumW ws := by
  induction ws with
  | nil => decide
  | cons p rest ih =>
    cases p with | mk w x =>
      simp only [sumW]
      have h1 : 0 ≤ w := hw (w, x) (List.Mem.head rest)
      have h2 : 0 ≤ sumW rest := ih (fun q hq => hw q (List.Mem.tail (w, x) hq))
      omega

private theorem sumW_zero_implies_sumWX_zero (ws : List (Int × Int))
    (hw : ∀ p, p ∈ ws → 0 ≤ p.1) (hz : sumW ws = 0) : sumWX ws = 0 := by
  induction ws with
  | nil => decide
  | cons p rest ih =>
    cases p with | mk w x =>
      simp only [sumW] at hz
      have h1 : 0 ≤ w := hw (w, x) (List.Mem.head rest)
      have h2 : 0 ≤ sumW rest := sumW_nonneg rest (fun q hq => hw q (List.Mem.tail (w, x) hq))
      have hw0 : w = 0 := by omega
      have hr0 : sumW rest = 0 := by omega
      simp only [sumWX, hw0, ih (fun q hq => hw q (List.Mem.tail (w, x) hq)) hr0]; grind

/-- Theorem 1: Universal incremental weighted-variance identity W*((W+w)(Q+w x^2) - (S+w x)^2) = (W+w)(WQ-S^2) + w(Wx-S)^2! -/
theorem weighted_incremental_variance_identity (W w x S Q : Int) :
    W * ((W + w) * (Q + w * x * x) - (S + w * x) * (S + w * x)) =
    (W + w) * (W * Q - S * S) + w * ((W * x - S) * (W * x - S)) := by
  grind

/-- Theorem 2: Universal non-negativity of weighted second moment 0 ≤ Σ w_i x_i^2 for non-negative weights! -/
theorem arbitrary_list_weighted_second_moment_nonneg (ws : List (Int × Int))
    (hw : ∀ p, p ∈ ws → 0 ≤ p.1) :
    0 ≤ sumWX2 ws := by
  induction ws with
  | nil => decide
  | cons p rest ih =>
    cases p with | mk w x =>
      simp only [sumWX2]
      have h1 : 0 ≤ w := hw (w, x) (List.Mem.head rest)
      have h2 := Int.mul_nonneg h1 (sq_nonneg x)
      have h3 := ih (fun q hq => hw q (List.Mem.tail (w, x) hq))
      grind

/-- Theorem 3: UNIVERSAL ARBITRARY-LENGTH WEIGHTED JENSEN INEQUALITY (Σ w_i x_i)^2 ≤ (Σ w_i)(Σ w_i x_i^2)! -/
theorem arbitrary_list_weighted_jensen_measure (ws : List (Int × Int))
    (hw : ∀ p, p ∈ ws → 0 ≤ p.1) :
    sumWX ws * sumWX ws ≤ sumW ws * sumWX2 ws := by
  induction ws with
  | nil => decide
  | cons p rest ih =>
    cases p with | mk w x =>
      simp only [sumW, sumWX, sumWX2]
      have hw_head : 0 ≤ w := hw (w, x) (List.Mem.head rest)
      have hw_rest : ∀ q, q ∈ rest → 0 ≤ q.1 := fun q hq => hw q (List.Mem.tail (w, x) hq)
      have hW_nn : 0 ≤ sumW rest := sumW_nonneg rest hw_rest
      have ih' := ih hw_rest
      by_cases hW0 : sumW rest = 0
      · have hS0 : sumWX rest = 0 := sumW_zero_implies_sumWX_zero rest hw_rest hW0
        have hQ_nn : 0 ≤ sumWX2 rest := arbitrary_list_weighted_second_moment_nonneg rest hw_rest
        have hmul := Int.mul_nonneg hw_head hQ_nn
        rw [hW0, hS0]; grind
      · have hW_pos : 0 < sumW rest := by omega
        have hupd := weighted_incremental_variance_identity (sumW rest) w x (sumWX rest) (sumWX2 rest)
        have hgap : 0 ≤ sumW rest * sumWX2 rest - sumWX rest * sumWX rest := by omega
        have ht1 := Int.mul_nonneg (by omega : 0 ≤ sumW rest + w) hgap
        have ht2 := Int.mul_nonneg hw_head (sq_nonneg (sumW rest * x - sumWX rest))
        have hprod : 0 ≤ sumW rest * ((sumW rest + w) * (sumWX2 rest + w * x * x) -
                         (sumWX rest + w * x) * (sumWX rest + w * x)) := by omega
        by_cases hok : (w * x + sumWX rest) * (w * x + sumWX rest) ≤
                       (w + sumW rest) * (w * x * x + sumWX2 rest)
        · exact hok
        · have hdiff : (sumW rest + w) * (sumWX2 rest + w * x * x) -
                       (sumWX rest + w * x) * (sumWX rest + w * x) < 0 := by grind
          have hbad : sumW rest * ((sumW rest + w) * (sumWX2 rest + w * x * x) -
                      (sumWX rest + w * x) * (sumWX rest + w * x)) < 0 :=
            Int.mul_neg_of_pos_of_neg hW_pos hdiff
          omega

end D4DiscreteDiscreteDiscreteArbitraryListWeightedJensenMeasureBridge
