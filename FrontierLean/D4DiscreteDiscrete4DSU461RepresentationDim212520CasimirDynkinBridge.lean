/-
  D4DiscreteDiscrete4DSU461RepresentationDim212520CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(461) representation dimensions (adj=212520, Sym^2=106491, Alt^2=106030) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU461RepresentationDim212520CasimirDynkinBridge

/-- Theorem 1: Exact SU(461) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su461_dim_decomposition :
    461 * 461 = 212520 + 1 ∧ 461 * 461 = 106491 + 106030 ∧ 106491 = 461 * (461 + 1) / 2 ∧ 106030 = 461 * (461 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(461) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su461_casimir_dynkin_sum_rule :
    106491 * (2 * (461 + 2) * (461 - 1)) + 106030 * (2 * (461 - 2) * (461 + 1)) = 2 * 461 * 461 * 212520 ∧
    2 * 461 * 461 * 212520 = 90329925840 := by
  decide

/-- Theorem 3: Exact SU(461) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su461_casimir_hierarchy :
    212520 < 2 * (461 - 2) * (461 + 1) ∧ 2 * (461 - 2) * (461 + 1) < 2 * 461 * 461 ∧
    2 * 461 * 461 < 2 * (461 + 2) * (461 - 1) := by
  decide

end D4DiscreteDiscrete4DSU461RepresentationDim212520CasimirDynkinBridge
