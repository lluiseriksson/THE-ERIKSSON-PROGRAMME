/-
  D4DiscreteDiscreteDiscreteGeometricSeriesExactIdentityAllRNBridge.lean
  Constructive Flagship Bridge #702 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-(r, n) Finite Geometric Series & Power-Difference Factorization (Constructive Induction):
  - Universal identity: (r - 1) * Σ_{k=0}^{n-1} r^k = r^n - 1  ∀ r ∈ Z, ∀ n ∈ N!
  - Universal difference of n-th powers: (a - b) * Σ_{k=0}^{n-1} a^k b^{n-1-k} = a^n - b^n ∀ a, b ∈ Z, ∀ n ∈ N!
  - Exact specialization r = 2: Σ_{k=0}^{n-1} 2^k = 2^n - 1 ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteGeometricSeriesExactIdentityAllRNBridge

def ipow (r : Int) : Nat → Int
  | 0 => 1
  | n + 1 => r * ipow r n

def geomSum (r : Int) : Nat → Int
  | 0 => 0
  | n + 1 => geomSum r n + ipow r n

def powDiffSum (a b : Int) : Nat → Int
  | 0 => 0
  | n + 1 => a * powDiffSum a b n + ipow b n

/-- Theorem 1: UNIVERSAL ALL-(r, n) GEOMETRIC SERIES (r - 1) * Σ_{k=0}^{n-1} r^k = r^n - 1! -/
theorem geometric_series_exact_all_rn (r : Int) (n : Nat) :
    (r - 1) * geomSum r n = ipow r n - 1 := by
  induction n with
  | zero => simp only [geomSum, ipow]; omega
  | succ m ih =>
    simp only [geomSum, ipow]
    grind

/-- Theorem 2: UNIVERSAL DIFFERENCE OF n-th POWERS (a - b) * powDiffSum a b n = a^n - b^n ∀ a, b, n! -/
theorem power_difference_factorization_all_abn (a b : Int) (n : Nat) :
    (a - b) * powDiffSum a b n = ipow a n - ipow b n := by
  induction n with
  | zero => simp only [powDiffSum, ipow]; omega
  | succ m ih =>
    simp only [powDiffSum, ipow]
    grind

/-- Theorem 3: Exact binary Mersenne specialization Σ_{k=0}^{n-1} 2^k = 2^n - 1 ∀ n ∈ N! -/
theorem binary_mersenne_sum_all_n (n : Nat) :
    geomSum 2 n = ipow 2 n - 1 := by
  have h := geometric_series_exact_all_rn 2 n
  omega

end D4DiscreteDiscreteDiscreteGeometricSeriesExactIdentityAllRNBridge
