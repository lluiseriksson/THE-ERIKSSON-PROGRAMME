/-
  D4DiscreteDiscrete4DSU409RepresentationDim167280CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(409) representation dimensions (adj=167280, Sym^2=83845, Alt^2=83436) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU409RepresentationDim167280CasimirDynkinBridge

/-- Theorem 1: Exact SU(409) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su409_dim_decomposition :
    409 * 409 = 167280 + 1 ∧ 409 * 409 = 83845 + 83436 ∧ 83845 = 409 * (409 + 1) / 2 ∧ 83436 = 409 * (409 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(409) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su409_casimir_dynkin_sum_rule :
    83845 * (2 * (409 + 2) * (409 - 1)) + 83436 * (2 * (409 - 2) * (409 + 1)) = 2 * 409 * 409 * 167280 ∧
    2 * 409 * 409 * 167280 = 55965531360 := by
  decide

/-- Theorem 3: Exact SU(409) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su409_casimir_hierarchy :
    167280 < 2 * (409 - 2) * (409 + 1) ∧ 2 * (409 - 2) * (409 + 1) < 2 * 409 * 409 ∧
    2 * 409 * 409 < 2 * (409 + 2) * (409 - 1) := by
  decide

end D4DiscreteDiscrete4DSU409RepresentationDim167280CasimirDynkinBridge
