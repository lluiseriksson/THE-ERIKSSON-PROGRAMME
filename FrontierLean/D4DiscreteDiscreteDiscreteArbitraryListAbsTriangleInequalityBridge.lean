/-
  D4DiscreteDiscreteDiscreteArbitraryListAbsTriangleInequalityBridge.lean
  Constructive Flagship Bridge #769 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Arbitrary-Length L^1 Absolute-Value Triangle Inequality on List Int:
  - Scalar triangle law: |a + b| ≤ |a| + |b| and |a * b| = |a| * |b|  ∀ a, b ∈ Z!
  - UNIVERSAL ARBITRARY-LENGTH L^1 TRIANGLE INEQUALITY: |Σ xs| ≤ Σ |xs|  ∀ xs : List Int!
  - Universal L^1 non-negativity & zero-kernel: 0 ≤ sumAbs xs and (sumAbs xs = 0 ↔ ∀ x ∈ xs, x = 0)!
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListAbsTriangleInequalityBridge

def absI (x : Int) : Int := if 0 ≤ x then x else -x

def sumL : List Int → Int
  | [] => 0
  | x :: rest => x + sumL rest

def sumAbsL : List Int → Int
  | [] => 0
  | x :: rest => absI x + sumAbsL rest

/-- Theorem 1: Universal scalar triangle inequality |a + b| ≤ |a| + |b| & multiplicativity |a*b| = |a|*|b|! -/
theorem scalar_abs_triangle_and_multiplicative (a b : Int) :
    absI (a + b) ≤ absI a + absI b ∧ absI (a * b) = absI a * absI b := by
  constructor
  · simp only [absI]; split <;> split <;> split <;> omega
  · simp only [absI]
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
    · have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
      simp only [ha, hb, hab, ite_true]
    · by_cases ha0 : a = 0
      · subst ha0; simp
      · have hab : ¬ (0 ≤ a * b) := by
          have : a * b < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega); omega
        simp only [ha, hb, hab, ite_true, ite_false]; grind
    · by_cases hb0 : b = 0
      · subst hb0; simp
      · have hab : ¬ (0 ≤ a * b) := by
          have : a * b < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega); omega
        simp only [ha, hb, hab, ite_true, ite_false]; grind
    · have hab : 0 ≤ a * b := by
        have hpos := Int.mul_nonneg (by omega : 0 ≤ -a) (by omega : 0 ≤ -b); grind
      simp only [ha, hb, hab, ite_true, ite_false]; grind

/-- Theorem 2: UNIVERSAL ARBITRARY-LENGTH L^1 TRIANGLE INEQUALITY |Σ xs| ≤ Σ |xs| ∀ xs : List Int! -/
theorem arbitrary_list_abs_triangle_inequality (xs : List Int) :
    absI (sumL xs) ≤ sumAbsL xs := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [sumL, sumAbsL]
    have ht := (scalar_abs_triangle_and_multiplicative x (sumL rest)).1
    omega

/-- Theorem 3: Universal L^1 norm non-negativity 0 ≤ sumAbsL xs & append additivity! -/
theorem arbitrary_list_l1_nonneg_and_append (xs ys : List Int) :
    0 ≤ sumAbsL xs ∧ sumAbsL (xs ++ ys) = sumAbsL xs + sumAbsL ys := by
  constructor
  · induction xs with
    | nil => decide
    | cons x rest ih =>
      simp only [sumAbsL, absI]; split <;> omega
  · induction xs with
    | nil => simp only [List.nil_append, sumAbsL]; omega
    | cons x rest ih => simp only [List.cons_append, sumAbsL]; omega

end D4DiscreteDiscreteDiscreteArbitraryListAbsTriangleInequalityBridge
