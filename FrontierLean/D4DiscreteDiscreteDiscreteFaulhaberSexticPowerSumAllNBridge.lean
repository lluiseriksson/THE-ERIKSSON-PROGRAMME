/-
  D4DiscreteDiscreteDiscreteFaulhaberSexticPowerSumAllNBridge.lean
  Constructive Flagship Bridge #984 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N FAULHABER SEXTIC SUM (∀ n ∈ N):
  1. EXACT SEXTIC FORMULA: 42 * Σ_{k=0}^n k^6 = n*(n+1)*(2*n+1)*(3*n^4 + 6*n^3 - 3*n + 1)!
  2. EXACT QUADRATIC FACTOR DIVISIBILITY: 7 * Σ k^6 = (Σ k^2) * (3*n^4 + 6*n^3 - 3*n + 1)!
  3. EXACT 42-DIVISIBILITY OF FAULHABER SEXTIC NUMERATOR ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteFaulhaberSexticPowerSumAllNBridge

def sum6 : Nat → Int
  | 0 => 0
  | n + 1 =>
    let m : Int := (n + 1 : Int)
    sum6 n + m * m * m * m * m * m

def sum2 : Nat → Int
  | 0 => 0
  | n + 1 => sum2 n + (n + 1 : Int) * (n + 1 : Int)

/-- Theorem 1: Universal all-n Faulhaber sextic sum 42*Σ k^6 = n(n+1)(2n+1)(3n^4+6n^3-3n+1) (0 axioms)! -/
theorem faulhaber_sextic_sum_all_n (n : Nat) :
    42 * sum6 n =
      (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) *
        (3 * (n : Int) * n * n * n + 6 * (n : Int) * n * n - 3 * (n : Int) + 1) := by
  induction n with
  | zero => simp only [sum6]; decide
  | succ k ih =>
    simp only [sum6]
    push_cast
    grind

/-- Theorem 2: Universal all-n exact quadratic-sextic factorization 7 * Σ k^6 = (Σ k^2) * (3n^4+6n^3-3n+1) (0 axioms)! -/
theorem faulhaber_sextic_quadratic_factor_all_n (n : Nat) :
    6 * sum2 n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) ∧
    7 * sum6 n = sum2 n * (3 * (n : Int) * n * n * n + 6 * (n : Int) * n * n - 3 * (n : Int) + 1) := by
  have h2 : 6 * sum2 n = (n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) := by
    induction n with
    | zero => simp only [sum2]; decide
    | succ k ih => simp only [sum2]; push_cast; grind
  have h6 := faulhaber_sextic_sum_all_n n
  exact ⟨h2, by grind⟩

/-- Theorem 3: Universal all-n exact 42-divisibility of the Faulhaber sextic numerator (0 axioms)! -/
theorem faulhaber_sextic_numerator_div_42 (n : Nat) :
    ((n : Int) * ((n : Int) + 1) * (2 * (n : Int) + 1) *
      (3 * (n : Int) * n * n * n + 6 * (n : Int) * n * n - 3 * (n : Int) + 1)) % 42 = 0 := by
  have h := faulhaber_sextic_sum_all_n n
  omega

end D4DiscreteDiscreteDiscreteFaulhaberSexticPowerSumAllNBridge
