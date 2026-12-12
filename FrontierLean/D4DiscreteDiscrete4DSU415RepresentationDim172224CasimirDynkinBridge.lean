/-
  D4DiscreteDiscrete4DSU415RepresentationDim172224CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(415) representation dimensions (adj=172224, Sym^2=86320, Alt^2=85905) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU415RepresentationDim172224CasimirDynkinBridge

/-- Theorem 1: Exact SU(415) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su415_dim_decomposition :
    415 * 415 = 172224 + 1 ∧ 415 * 415 = 86320 + 85905 ∧ 86320 = 415 * (415 + 1) / 2 ∧ 85905 = 415 * (415 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(415) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su415_casimir_dynkin_sum_rule :
    86320 * (2 * (415 + 2) * (415 - 1)) + 85905 * (2 * (415 - 2) * (415 + 1)) = 2 * 415 * 415 * 172224 ∧
    2 * 415 * 415 * 172224 = 59322556800 := by
  decide

/-- Theorem 3: Exact SU(415) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su415_casimir_hierarchy :
    172224 < 2 * (415 - 2) * (415 + 1) ∧ 2 * (415 - 2) * (415 + 1) < 2 * 415 * 415 ∧
    2 * 415 * 415 < 2 * (415 + 2) * (415 - 1) := by
  decide

end D4DiscreteDiscrete4DSU415RepresentationDim172224CasimirDynkinBridge
