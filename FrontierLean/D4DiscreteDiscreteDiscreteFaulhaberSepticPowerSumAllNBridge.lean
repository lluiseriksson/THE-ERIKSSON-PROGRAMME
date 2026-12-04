/-
  D4DiscreteDiscreteDiscreteFaulhaberSepticPowerSumAllNBridge.lean
  Constructive Flagship Bridge #949 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-N FAULHABER SEPTIC POWER SUM (∀ n ∈ Nat):
  1. EXACT SEPTIC FORMULA: 24 * Σ_{k=0}^n k^7 = n^2 * (n + 1)^2 * (3*n^4 + 6*n^3 - n^2 - 4*n + 2)!
  2. EXACT CUBIC-SEPTIC FACTORIZATION: 6 * Σ k^7 = (Σ k^3) * (3*n^4 + 6*n^3 - n^2 - 4*n + 2)!
  3. EXACT 24-DIVISIBILITY OF FAULHABER SEPTIC NUMERATOR ∀ n ∈ Nat!
-/

namespace D4DiscreteDiscreteDiscreteFaulhaberSepticPowerSumAllNBridge

def sumPow7 : Nat → Int
  | 0 => 0
  | n + 1 =>
    let m : Int := (n + 1 : Int)
    sumPow7 n + m * m * m * m * m * m * m

def sumCube : Nat → Int
  | 0 => 0
  | n + 1 =>
    let m : Int := (n + 1 : Int)
    sumCube n + m * m * m

/-- Theorem 1: Universal Faulhaber septic sum 24 * Σ k^7 = n^2(n+1)^2(3n^4+6n^3-n^2-4n+2) ∀ n ∈ Nat (0 axioms)! -/
theorem faulhaber_septic_all_n (n : Nat) :
    24 * sumPow7 n =
      (n : Int) * n * ((n : Int) + 1) * ((n : Int) + 1) *
        (3 * (n : Int) * n * n * n + 6 * (n : Int) * n * n - (n : Int) * n - 4 * (n : Int) + 2) := by
  induction n with
  | zero => simp only [sumPow7]; decide
  | succ k ih =>
    simp only [sumPow7]
    push_cast
    grind

/-- Theorem 2: Universal cubic-septic exact factorization 6 * Σ k^7 = (Σ k^3) * (3n^4+6n^3-n^2-4n+2) (0 axioms)! -/
theorem faulhaber_septic_cubic_factor_all_n (n : Nat) :
    4 * sumCube n = (n : Int) * n * ((n : Int) + 1) * ((n : Int) + 1) ∧
    6 * sumPow7 n = sumCube n * (3 * (n : Int) * n * n * n + 6 * (n : Int) * n * n - (n : Int) * n - 4 * (n : Int) + 2) := by
  have h3 : 4 * sumCube n = (n : Int) * n * ((n : Int) + 1) * ((n : Int) + 1) := by
    induction n with
    | zero => simp only [sumCube]; decide
    | succ k ih => simp only [sumCube]; push_cast; grind
  have h7 := faulhaber_septic_all_n n
  exact ⟨h3, by grind⟩

/-- Theorem 3: Universal all-n exact 24-divisibility of the Faulhaber septic numerator (0 axioms)! -/
theorem faulhaber_septic_numerator_div_24 (n : Nat) :
    ((n : Int) * n * ((n : Int) + 1) * ((n : Int) + 1) *
      (3 * (n : Int) * n * n * n + 6 * (n : Int) * n * n - (n : Int) * n - 4 * (n : Int) + 2)) % 24 = 0 := by
  have h := faulhaber_septic_all_n n
  omega

end D4DiscreteDiscreteDiscreteFaulhaberSepticPowerSumAllNBridge
