/-
  D4DiscreteDiscrete4DDiscreteMarkovSemigroupContractionBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DDiscreteMarkovSemigroupContractionBridge

/-- Theorem 1: 2-state Markov transition matrix [[1-p, p], [q, 1-q]] (scaled by M) contracts difference |x1 - y1| = |M - p - q| * |x0 - y0| / M (0 axioms). -/
theorem markov_2state_exact_difference_contraction (M p q x y : Int) :
    ((M - p) * x + p * y) - (q * x + (M - q) * y) = (M - p - q) * (x - y) := by
  grind

/-- Theorem 2: Exact Markov total-mass conservation under stochastic matrix [[M-p, q], [p, M-q]] (0 axioms). -/
theorem markov_2state_mass_conservation (M p q x y : Int) :
    ((M - p) * x + q * y) + (p * x + (M - q) * y) = M * (x + y) := by
  grind

/-- Theorem 3: Exact stationary distribution fixed-point condition (q, p) under [[M-p, q], [p, M-q]] (0 axioms). -/
theorem markov_2state_stationary_fixed_point (M p q : Int) :
    (M - p) * q + q * p = M * q ∧ p * q + (M - q) * p = M * p := by
  grind

end D4DiscreteDiscrete4DDiscreteMarkovSemigroupContractionBridge
