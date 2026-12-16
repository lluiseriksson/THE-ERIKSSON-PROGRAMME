/-
  D4DiscreteDiscrete4DSU490RepresentationDim240099CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(490) representation dimensions (adj=240099, Sym^2=120295, Alt^2=119805) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU490RepresentationDim240099CasimirDynkinBridge

/-- Theorem 1: Exact SU(490) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su490_dim_decomposition :
    490 * 490 = 240099 + 1 ∧ 490 * 490 = 120295 + 119805 ∧ 120295 = 490 * (490 + 1) / 2 ∧ 119805 = 490 * (490 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(490) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su490_casimir_dynkin_sum_rule :
    120295 * (2 * (490 + 2) * (490 - 1)) + 119805 * (2 * (490 - 2) * (490 + 1)) = 2 * 490 * 490 * 240099 ∧
    2 * 490 * 490 * 240099 = 115295539800 := by
  decide

/-- Theorem 3: Exact SU(490) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su490_casimir_hierarchy :
    240099 < 2 * (490 - 2) * (490 + 1) ∧ 2 * (490 - 2) * (490 + 1) < 2 * 490 * 490 ∧
    2 * 490 * 490 < 2 * (490 + 2) * (490 - 1) := by
  decide

end D4DiscreteDiscrete4DSU490RepresentationDim240099CasimirDynkinBridge
