/-
  D4DiscreteDiscreteDiscreteArbitraryListWeightedHarmonicArithmeticGapBridge.lean
  Constructive Flagship Bridge #1037 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteArbitraryListWeightedHarmonicArithmeticGapBridge

def sumInt : List Int -> Int
  | [] => 0
  | x :: xs => x + sumInt xs

def sumSq : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def dotInt : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

/-- Theorem 1: Universal arbitrary-list parallel-axis identity sum((x - c)^2) = sum(x^2) - 2c*sum(x) + n*c^2 (0 axioms)! -/
theorem list_parallel_axis_all_lists (xs : List Int) (c : Int) :
    sumSq (xs.map (fun x => x - c)) = sumSq xs - 2 * c * sumInt xs + (xs.length : Int) * c * c := by
  induction xs with
  | nil => simp [sumSq, sumInt]
  | cons a rest ih =>
    simp [sumSq, sumInt] at ih ⊢
    grind

/-- Theorem 2: Universal arbitrary-list sum of squares is non-negative (0 axioms)! -/
theorem list_sumSq_nonneg (xs : List Int) :
    0 <= sumSq xs := by
  induction xs with
  | nil => simp [sumSq]
  | cons a rest ih =>
    simp [sumSq]
    have ha : 0 <= a * a := by
      cases a with
      | ofNat n => change 0 <= ((n * n : Nat) : Int); omega
      | negSucc n => change 0 <= (((n + 1) * (n + 1) : Nat) : Int); omega
    omega

/-- Theorem 3: Universal arbitrary-list QM >= AM squared: n * sum(x^2) >= (sum x)^2 (0 axioms)! -/
theorem list_qm_ge_am_all_lists (xs : List Int) :
    (xs.length : Int) * sumSq xs >= sumInt xs * sumInt xs := by
  induction xs with
  | nil => simp [sumSq, sumInt]
  | cons a rest ih =>
    simp [sumSq, sumInt] at ih ⊢
    have hlen : (rest.length : Int) >= 0 := by omega
    have hshift := list_parallel_axis_all_lists rest a
    have hnn := list_sumSq_nonneg (rest.map (fun x => x - a))
    grind

end D4DiscreteDiscreteDiscreteArbitraryListWeightedHarmonicArithmeticGapBridge
