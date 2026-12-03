/-
  D4DiscreteDiscreteDiscreteArbitraryListSumAppendMonotonicityBridge.lean
  Constructive Flagship Bridge #719 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length List Summation Homomorphism & Componentwise Monotonicity:
  - Exact append homomorphism: sumL (xs ++ ys) = sumL xs + sumL ys   ∀ xs, ys : List Int!
  - Exact reversal invariance: sumL xs.reverse = sumL xs             ∀ xs : List Int!
  - Exact componentwise comparison: (∀ (x,y) ∈ ps, x ≤ y) → sumLeft ps ≤ sumRight ps!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListSumAppendMonotonicityBridge

def sumL : List Int → Int
  | [] => 0
  | x :: rest => x + sumL rest

def sumLeft : List (Int × Int) → Int
  | [] => 0
  | (x, _) :: rest => x + sumLeft rest

def sumRight : List (Int × Int) → Int
  | [] => 0
  | (_, y) :: rest => y + sumRight rest

/-- Theorem 1: Universal arbitrary-length append additivity sumL (xs ++ ys) = sumL xs + sumL ys! -/
theorem arbitrary_list_sum_append_additive (xs ys : List Int) :
    sumL (xs ++ ys) = sumL xs + sumL ys := by
  induction xs with
  | nil => simp only [List.nil_append, sumL]; omega
  | cons x rest ih => simp only [List.cons_append, sumL]; omega

/-- Theorem 2: Universal arbitrary-length reversal invariance sumL xs.reverse = sumL xs! -/
theorem arbitrary_list_sum_reverse_invariant (xs : List Int) :
    sumL xs.reverse = sumL xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [List.reverse_cons]
    rw [arbitrary_list_sum_append_additive rest.reverse [x], ih]
    simp only [sumL]; omega

/-- Theorem 3: Universal componentwise monotonicity (∀ (x,y) ∈ ps, x ≤ y) → sumLeft ps ≤ sumRight ps! -/
theorem arbitrary_list_sum_monotone (ps : List (Int × Int))
    (hle : ∀ p, p ∈ ps → p.1 ≤ p.2) :
    sumLeft ps ≤ sumRight ps := by
  induction ps with
  | nil => decide
  | cons p rest ih =>
    cases p with | mk x y =>
      simp only [sumLeft, sumRight]
      have hhead : x ≤ y := hle (x, y) (List.Mem.head rest)
      have htail : sumLeft rest ≤ sumRight rest := ih (fun q hq => hle q (List.Mem.tail (x, y) hq))
      omega

end D4DiscreteDiscreteDiscreteArbitraryListSumAppendMonotonicityBridge
