/-
  D4DiscreteDiscrete4DSU341RepresentationDim116280CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(341) representation dimensions (adj=116280, Sym^2=58311, Alt^2=57970) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU341RepresentationDim116280CasimirDynkinBridge

/-- Theorem 1: Exact SU(341) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su341_dim_decomposition :
    341 * 341 = 116280 + 1 ∧ 341 * 341 = 58311 + 57970 ∧ 58311 = 341 * (341 + 1) / 2 ∧ 57970 = 341 * (341 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(341) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su341_casimir_dynkin_sum_rule :
    58311 * (2 * (341 + 2) * (341 - 1)) + 57970 * (2 * (341 - 2) * (341 + 1)) = 2 * 341 * 341 * 116280 ∧
    2 * 341 * 341 * 116280 = 27042309360 := by
  decide

/-- Theorem 3: Exact SU(341) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su341_casimir_hierarchy :
    116280 < 2 * (341 - 2) * (341 + 1) ∧ 2 * (341 - 2) * (341 + 1) < 2 * 341 * 341 ∧
    2 * 341 * 341 < 2 * (341 + 2) * (341 - 1) := by
  decide

end D4DiscreteDiscrete4DSU341RepresentationDim116280CasimirDynkinBridge
