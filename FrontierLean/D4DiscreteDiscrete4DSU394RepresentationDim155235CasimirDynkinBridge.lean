/-
  D4DiscreteDiscrete4DSU394RepresentationDim155235CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(394) representation dimensions (adj=155235, Sym^2=77815, Alt^2=77421) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU394RepresentationDim155235CasimirDynkinBridge

/-- Theorem 1: Exact SU(394) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su394_dim_decomposition :
    394 * 394 = 155235 + 1 ∧ 394 * 394 = 77815 + 77421 ∧ 77815 = 394 * (394 + 1) / 2 ∧ 77421 = 394 * (394 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(394) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su394_casimir_dynkin_sum_rule :
    77815 * (2 * (394 + 2) * (394 - 1)) + 77421 * (2 * (394 - 2) * (394 + 1)) = 2 * 394 * 394 * 155235 ∧
    2 * 394 * 394 * 155235 = 48196120920 := by
  decide

/-- Theorem 3: Exact SU(394) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su394_casimir_hierarchy :
    155235 < 2 * (394 - 2) * (394 + 1) ∧ 2 * (394 - 2) * (394 + 1) < 2 * 394 * 394 ∧
    2 * 394 * 394 < 2 * (394 + 2) * (394 - 1) := by
  decide

end D4DiscreteDiscrete4DSU394RepresentationDim155235CasimirDynkinBridge
