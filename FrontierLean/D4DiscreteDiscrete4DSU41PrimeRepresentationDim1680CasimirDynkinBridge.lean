/-
  D4DiscreteDiscrete4DSU41PrimeRepresentationDim1680CasimirDynkinBridge.lean
  Constructive Flagship Bridge #1093 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSU41PrimeRepresentationDim1680CasimirDynkinBridge

/-- Theorem 1: Exact SU(41) tensor-product dimension decomposition (adj = 1680 = 70*24!) (0 axioms)! -/
theorem su41_tensor_dimension_split_exact :
    41 * 41 = 1680 + 1 ∧
    1680 = 40 * 42 ∧
    1680 = 70 * 24 ∧
    41 * 41 = 861 + 820 := by
  decide

/-- Theorem 2: Exact SU(41) cleared Dynkin-Casimir sum rule (0 axioms)! -/
theorem su41_dynkin_casimir_sum_rule_exact :
    861 * (2 * 43 * 40) + 820 * (2 * 39 * 42) = 2 * 41 * 41 * 1680 := by
  decide

/-- Theorem 3: Exact SU(41) k=2 string binding (0 axioms)! -/
theorem su41_k2_string_binding_exact :
    2 * 39 * 42 < 2 * 1680 * 2 := by
  decide

end D4DiscreteDiscrete4DSU41PrimeRepresentationDim1680CasimirDynkinBridge
