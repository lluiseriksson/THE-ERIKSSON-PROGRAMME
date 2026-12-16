/-
  D4DiscreteDiscrete4DSU496Perf3RepresentationDim246015CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(496) representation dimensions (adj=246015, Sym^2=123256, Alt^2=122760) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU496Perf3RepresentationDim246015CasimirDynkinBridge

/-- Theorem 1: Exact SU(496) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su496_dim_decomposition :
    496 * 496 = 246015 + 1 ∧ 496 * 496 = 123256 + 122760 ∧ 123256 = 496 * (496 + 1) / 2 ∧ 122760 = 496 * (496 - 1) / 2 ∧
    496 = 16 * 31 ∧ 496 = 31 * 32 / 2 ∧ 246015 = 495 * 497 := by
  decide

/-- Theorem 2: Exact SU(496) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su496_casimir_dynkin_sum_rule :
    123256 * (2 * (496 + 2) * (496 - 1)) + 122760 * (2 * (496 - 2) * (496 + 1)) = 2 * 496 * 496 * 246015 ∧
    2 * 496 * 496 * 246015 = 121047252480 := by
  decide

/-- Theorem 3: Exact SU(496) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su496_casimir_hierarchy :
    246015 < 2 * (496 - 2) * (496 + 1) ∧ 2 * (496 - 2) * (496 + 1) < 2 * 496 * 496 ∧
    2 * 496 * 496 < 2 * (496 + 2) * (496 - 1) := by
  decide

end D4DiscreteDiscrete4DSU496Perf3RepresentationDim246015CasimirDynkinBridge
