/-
  D4DiscreteDiscreteDiscreteChebyshevFKG4StateCorrelationBridge.lean
  Constructive Flagship Bridge #644 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal 4-State Discrete Chebyshev-Sum / FKG Positive-Correlation Inequality:
  For ANY four pairs (a_1..a_4) and (b_1..b_4) with a_1 ≤ a_2 ≤ a_3 ≤ a_4 and b_1 ≤ b_2 ≤ b_3 ≤ b_4:
  - Exact 6-pair covariance identity:
      4 * Σ_{i=1}^4 a_i b_i - (Σ a_i)(Σ b_i) = Σ_{1 ≤ i < j ≤ 4} (a_j - a_i) * (b_j - b_i) ≥ 0!
  - Anti-monotonicity reverse inequality: if b_1 ≥ b_2 ≥ b_3 ≥ b_4, then 4 * Σ a_i b_i ≤ (Σ a_i)(Σ b_i)!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevFKG4StateCorrelationBridge

/-- Theorem 1: Universal 8-variable 4-state Chebyshev covariance = sum of all 6 pairwise products! -/
theorem chebyshev_fkg_4state_exact_covariance_identity
    (a1 a2 a3 a4 b1 b2 b3 b4 : Int) :
    4 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) - (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4) =
    (a2 - a1) * (b2 - b1) + (a3 - a1) * (b3 - b1) + (a4 - a1) * (b4 - b1) +
    (a3 - a2) * (b3 - b2) + (a4 - a2) * (b4 - b2) + (a4 - a3) * (b4 - b3) := by
  grind

/-- Theorem 2: Universal 4-state co-monotone FKG positive-correlation inequality! -/
theorem chebyshev_fkg_4state_positive_correlation
    (a1 a2 a3 a4 b1 b2 b3 b4 : Int)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3) (ha3 : a3 ≤ a4)
    (hb1 : b1 ≤ b2) (hb2 : b2 ≤ b3) (hb3 : b3 ≤ b4) :
    (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4) ≤ 4 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) := by
  have hid := chebyshev_fkg_4state_exact_covariance_identity a1 a2 a3 a4 b1 b2 b3 b4
  have t1 := Int.mul_nonneg (by omega : 0 ≤ a2 - a1) (by omega : 0 ≤ b2 - b1)
  have t2 := Int.mul_nonneg (by omega : 0 ≤ a3 - a1) (by omega : 0 ≤ b3 - b1)
  have t3 := Int.mul_nonneg (by omega : 0 ≤ a4 - a1) (by omega : 0 ≤ b4 - b1)
  have t4 := Int.mul_nonneg (by omega : 0 ≤ a3 - a2) (by omega : 0 ≤ b3 - b2)
  have t5 := Int.mul_nonneg (by omega : 0 ≤ a4 - a2) (by omega : 0 ≤ b4 - b2)
  have t6 := Int.mul_nonneg (by omega : 0 ≤ a4 - a3) (by omega : 0 ≤ b4 - b3)
  omega

/-- Theorem 3: Universal 4-state anti-monotone negative-correlation inequality! -/
theorem chebyshev_fkg_4state_anti_monotone_bound
    (a1 a2 a3 a4 b1 b2 b3 b4 : Int)
    (ha1 : a1 ≤ a2) (ha2 : a2 ≤ a3) (ha3 : a3 ≤ a4)
    (hb1 : b2 ≤ b1) (hb2 : b3 ≤ b2) (hb3 : b4 ≤ b3) :
    4 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ≤ (a1 + a2 + a3 + a4) * (b1 + b2 + b3 + b4) := by
  have h := chebyshev_fkg_4state_positive_correlation a1 a2 a3 a4 (-b1) (-b2) (-b3) (-b4)
    ha1 ha2 ha3 (by omega) (by omega) (by omega)
  grind

end D4DiscreteDiscreteDiscreteChebyshevFKG4StateCorrelationBridge
