/-
  D4DiscreteDiscrete4DSU465RepresentationDim216224CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(465) representation dimensions (adj=216224, Sym^2=108345, Alt^2=107880) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU465RepresentationDim216224CasimirDynkinBridge

/-- Theorem 1: Exact SU(465) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su465_dim_decomposition :
    465 * 465 = 216224 + 1 ∧ 465 * 465 = 108345 + 107880 ∧ 108345 = 465 * (465 + 1) / 2 ∧ 107880 = 465 * (465 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(465) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su465_casimir_dynkin_sum_rule :
    108345 * (2 * (465 + 2) * (465 - 1)) + 107880 * (2 * (465 - 2) * (465 + 1)) = 2 * 465 * 465 * 216224 ∧
    2 * 465 * 465 * 216224 = 93506068800 := by
  decide

/-- Theorem 3: Exact SU(465) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su465_casimir_hierarchy :
    216224 < 2 * (465 - 2) * (465 + 1) ∧ 2 * (465 - 2) * (465 + 1) < 2 * 465 * 465 ∧
    2 * 465 * 465 < 2 * (465 + 2) * (465 - 1) := by
  decide

end D4DiscreteDiscrete4DSU465RepresentationDim216224CasimirDynkinBridge
