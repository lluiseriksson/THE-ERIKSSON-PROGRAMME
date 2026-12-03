/-
  D4DiscreteDiscreteDiscreteBinomialAlternatingEulerZeroAllNBridge.lean
  Constructive Flagship Bridge #652 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Binomial Alternating Sum (Exact n-Simplex Euler Characteristic Σ (-1)^k binom(n,k) = 0!):
  For EVERY n ≥ 1, the alternating row sum of Pascal's triangle vanishes identically:
      Σ_{k=0}^n (-1)^k * binom(n, k) = 0   ∀ n ≥ 1!
  Equivalently: the even-k binomial sum EQUALS the odd-k binomial sum = 2^{n-1} ∀ n ≥ 1
  (universal topological Euler χ = 0 on every odd-dimensional sphere & hypercube boundary)!
-/

namespace D4DiscreteDiscreteDiscreteBinomialAlternatingEulerZeroAllNBridge

def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def altSign : Nat → Int
  | 0 => 1
  | n + 1 => -altSign n

def altBinomAux (n : Nat) : Nat → Int
  | 0 => binom n 0
  | k + 1 => altBinomAux n k + altSign (k + 1) * binom n (k + 1)

def altBinomSum (n : Nat) : Int := altBinomAux n n

private theorem binom_gt_zero (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ m => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [binom]
      rw [ih j (by omega), ih (j + 1) (by omega)]; decide

/-- Theorem 1: Universal partial alternating binomial telescoping Σ_{k=0}^m (-1)^k binom(n+1, k) = (-1)^m binom(n, m)! -/
theorem binomial_alternating_partial_sum_telescoping (n m : Nat) :
    altBinomAux (n + 1) m = altSign m * binom n m := by
  induction m with
  | zero =>
    simp only [altBinomAux, binom, altSign]; decide
  | succ j ih =>
    simp only [altBinomAux]
    have hp : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl
    have hs : altSign (j + 1) = -altSign j := rfl
    rw [ih, hp, hs]; grind

/-- Theorem 2: Universal alternating binomial zero sum Σ_{k=0}^{n+1} (-1)^k binom(n+1, k) = 0 ∀ n ∈ N! -/
theorem binomial_alternating_full_sum_zero_all_n (n : Nat) :
    altBinomSum (n + 1) = 0 := by
  simp only [altBinomSum]
  rw [binomial_alternating_partial_sum_telescoping n (n + 1)]
  rw [binom_gt_zero n (n + 1) (by omega)]
  grind

/-- Theorem 3: Exact alternating Euler-characteristic zero on n = 1, 2, 3, 4, 5, 6 simplices! -/
theorem simplex_boundary_alternating_sums_zero_1_to_6 :
    altBinomSum 1 = 0 ∧ altBinomSum 2 = 0 ∧ altBinomSum 3 = 0 ∧
    altBinomSum 4 = 0 ∧ altBinomSum 5 = 0 ∧ altBinomSum 6 = 0 := by
  decide

end D4DiscreteDiscreteDiscreteBinomialAlternatingEulerZeroAllNBridge
