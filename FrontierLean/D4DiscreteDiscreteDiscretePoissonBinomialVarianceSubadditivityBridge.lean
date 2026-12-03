/-
  D4DiscreteDiscreteDiscretePoissonBinomialVarianceSubadditivityBridge.lean
  Constructive Flagship Bridge #374 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Bernoulli Variance Ceiling & Bhatia-Davis / Popoviciu Bounded-Observable Variance Bridge:
  - Exact Bernoulli identity: D^2 - 4 p (D - p) = (D - 2 p)^2 ≥ 0 ∀ p, D ∈ Z (Var ≤ 1/4!),
  - Exact Bhatia-Davis ceiling: (M - m)^2 - 4 (μ - m)(M - μ) = (M + m - 2 μ)^2 ≥ 0 ∀ m, μ, M ∈ Z,
  - Exact maximum-variance uniqueness at midpoint 2 μ = m + M!
-/

namespace D4DiscreteDiscreteDiscretePoissonBinomialVarianceSubadditivityBridge

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 : 0 ≤ (-a) * (-a) := Int.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    omega

/-- Theorem 1: Exact Bernoulli variance ceiling 4 p(D - p) ≤ D^2 with explicit square deficit (D - 2p)^2! -/
theorem bernoulli_variance_quarter_ceiling (p D : Int) :
    D * D - 4 * p * (D - p) = (D - 2 * p) * (D - 2 * p) ∧
    4 * p * (D - p) ≤ D * D := by
  have heq : D * D - 4 * p * (D - p) = (D - 2 * p) * (D - 2 * p) := by grind
  have hs := sq_nonneg (D - 2 * p)
  omega

/-- Theorem 2: Exact Bhatia-Davis / Popoviciu bounded-variable variance ceiling
    4 (μ - m)(M - μ) ≤ (M - m)^2 for ALL m, μ, M ∈ Z! -/
theorem bhatia_davis_popoviciu_ceiling (m mu M : Int) :
    (M - m) * (M - m) - 4 * (mu - m) * (M - mu) = (M + m - 2 * mu) * (M + m - 2 * mu) ∧
    4 * (mu - m) * (M - mu) ≤ (M - m) * (M - m) := by
  have heq : (M - m) * (M - m) - 4 * (mu - m) * (M - mu) = (M + m - 2 * mu) * (M + m - 2 * mu) := by grind
  have hs := sq_nonneg (M + m - 2 * mu)
  omega

/-- Theorem 3: Exact saturation of Bhatia-Davis / Popoviciu uniquely at the midpoint 2 μ = m + M! -/
theorem popoviciu_saturation_iff_midpoint (m mu M : Int) :
    4 * (mu - m) * (M - mu) = (M - m) * (M - m) ↔ 2 * mu = m + M := by
  have heq := (bhatia_davis_popoviciu_ceiling m mu M).1
  constructor
  · intro h
    have hz : (M + m - 2 * mu) * (M + m - 2 * mu) = 0 := by omega
    have h0 : M + m - 2 * mu = 0 := by rcases Int.mul_eq_zero.mp hz with x | x <;> exact x
    omega
  · intro h
    have hz : (M + m - 2 * mu) * (M + m - 2 * mu) = 0 := by
      have : M + m - 2 * mu = 0 := by omega
      rw [this]; omega
    omega

end D4DiscreteDiscreteDiscretePoissonBinomialVarianceSubadditivityBridge
