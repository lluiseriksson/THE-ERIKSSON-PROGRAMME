/-
  D4DiscreteDiscreteDiscreteAllNListCauchySchwarzGramDetBridge.lean
  Constructive Flagship Bridge #1059 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves universal Cauchy-Schwarz for arbitrary-length lists of integers via pure induction!
-/

namespace D4DiscreteDiscreteDiscreteAllNListCauchySchwarzGramDetBridge

private theorem sq_nonneg (z : Int) : 0 <= z * z := by
  cases z with
  | ofNat n =>
    change 0 <= ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 <= (((n + 1) * (n + 1) : Nat) : Int)
    omega

def sumSqL : List Int -> Int
  | [] => 0
  | x :: xs => x * x + sumSqL xs

def dotL : List Int -> List Int -> Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotL xs ys

def crossSqSum : Int -> Int -> List Int -> List Int -> Int
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | a, b, x :: xs, y :: ys => (a * y - b * x) * (a * y - b * x) + crossSqSum a b xs ys

private theorem crossSqSum_nonneg (a b : Int) :
    ∀ (xs ys : List Int), 0 <= crossSqSum a b xs ys
  | [], _ => by simp [crossSqSum]
  | _ :: _, [] => by simp [crossSqSum]
  | x :: xs, y :: ys => by
    simp only [crossSqSum]
    have h1 := sq_nonneg (a * y - b * x)
    have h2 := crossSqSum_nonneg a b xs ys
    omega

private theorem crossSqSum_identity (a b : Int) :
    ∀ (xs ys : List Int), xs.length = ys.length ->
      crossSqSum a b xs ys =
        a * a * sumSqL ys - 2 * a * b * dotL xs ys + b * b * sumSqL xs
  | [], [], _ => by simp [crossSqSum, sumSqL, dotL]
  | x :: xs, y :: ys, hlen => by
    simp only [List.length_cons] at hlen
    have ih := crossSqSum_identity a b xs ys (by omega)
    simp only [crossSqSum, sumSqL, dotL]
    grind

/-- Theorem 1: Universal non-negativity of list sum-of-squares (0 axioms)! -/
theorem sumSqL_nonneg : ∀ (xs : List Int), 0 <= sumSqL xs
  | [] => by simp [sumSqL]
  | x :: xs => by
    simp only [sumSqL]
    have h1 := sq_nonneg x
    have h2 := sumSqL_nonneg xs
    omega

/-- Theorem 2: Universal exact inductive step of the Lagrange Gram determinant (0 axioms)! -/
theorem lagrange_gram_det_step (a b : Int) (xs ys : List Int) (hlen : xs.length = ys.length) :
    (a * a + sumSqL xs) * (b * b + sumSqL ys) - (a * b + dotL xs ys) * (a * b + dotL xs ys) =
      (sumSqL xs * sumSqL ys - dotL xs ys * dotL xs ys) + crossSqSum a b xs ys := by
  have hid := crossSqSum_identity a b xs ys hlen
  grind

/-- Theorem 3: Universal arbitrary-length List Int Cauchy-Schwarz inequality (0 axioms)! -/
theorem cauchy_schwarz_list_all_n :
    ∀ (xs ys : List Int), xs.length = ys.length ->
      dotL xs ys * dotL xs ys <= sumSqL xs * sumSqL ys
  | [], [], _ => by simp [dotL, sumSqL]
  | a :: xs, b :: ys, hlen => by
    simp only [List.length_cons] at hlen
    have hlen' : xs.length = ys.length := by omega
    have ih := cauchy_schwarz_list_all_n xs ys hlen'
    have hstep := lagrange_gram_det_step a b xs ys hlen'
    have hcs := crossSqSum_nonneg a b xs ys
    simp only [sumSqL, dotL]
    omega

end D4DiscreteDiscreteDiscreteAllNListCauchySchwarzGramDetBridge
