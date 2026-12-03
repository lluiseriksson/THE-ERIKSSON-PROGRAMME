/-
  D4DiscreteDiscreteDiscreteTriadicAndWeightedBinaryMomentAllNBridge.lean
  Constructive Flagship Bridge #523 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Constructive RG Scale-Factor Summations (b = 3 Triadic & b = 2 Dyadic Weighted Moments):
  - Exact b = 3 RG geometric series: 2 * Σ_{k=0}^n 3^k + 1 = 3^{n+1} ∀ n ∈ N!
  - Exact b = 2 weighted scale-depth moment: Σ_{k=0}^n k * 2^k + 2 = (n - 1) * 2^{n+1} + 4,
    equivalently (subtraction-free): Σ_{k=0}^n k * 2^k + 2^{n+1} = n * 2^{n+1} + 2 ∀ n ∈ N!
  - Exact b = 2 alternating-sign sum: 3 * Σ_{k=0}^n (-2)^k = 1 - (-2)^{n+1} ∀ n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteTriadicAndWeightedBinaryMomentAllNBridge

def pow3 : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * pow3 n

def sumPow3 : Nat → Nat
  | 0 => 1
  | n + 1 => sumPow3 n + pow3 (n + 1)

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def weightedPow2 : Nat → Nat
  | 0 => 0
  | n + 1 => weightedPow2 n + (n + 1) * pow2 (n + 1)

def powNeg2 : Nat → Int
  | 0 => 1
  | n + 1 => -2 * powNeg2 n

def sumPowNeg2 : Nat → Int
  | 0 => 1
  | n + 1 => sumPowNeg2 n + powNeg2 (n + 1)

/-- Theorem 1: Universal b = 3 triadic RG geometric sum 2 * Σ_{k=0}^n 3^k + 1 = 3^{n+1} ∀ n ∈ N! -/
theorem triadic_geometric_sum_all_n (n : Nat) :
    2 * sumPow3 n + 1 = pow3 (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumPow3, pow3] at ih ⊢
    grind

/-- Theorem 2: Universal dyadic weighted RG moment Σ_{k=0}^n k * 2^k + 2^{n+1} = n * 2^{n+1} + 2 ∀ n ∈ N! -/
theorem dyadic_weighted_scale_moment_all_n (n : Nat) :
    weightedPow2 n + pow2 (n + 1) = n * pow2 (n + 1) + 2 := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [weightedPow2, pow2] at ih ⊢
    grind

/-- Theorem 3: Universal alternating-dyadic geometric sum 3 * Σ_{k=0}^n (-2)^k = 1 - (-2)^{n+1} ∀ n ∈ N! -/
theorem alternating_dyadic_sum_all_n (n : Nat) :
    3 * sumPowNeg2 n = 1 - powNeg2 (n + 1) := by
  induction n with
  | zero => decide
  | succ m ih =>
    simp only [sumPowNeg2, powNeg2] at ih ⊢
    grind

end D4DiscreteDiscreteDiscreteTriadicAndWeightedBinaryMomentAllNBridge
