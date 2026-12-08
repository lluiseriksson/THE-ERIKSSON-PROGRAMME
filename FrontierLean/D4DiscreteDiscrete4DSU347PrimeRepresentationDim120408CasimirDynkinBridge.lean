/-
  D4DiscreteDiscrete4DSU347PrimeRepresentationDim120408CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(347) representation dimensions (adj=120408, Sym^2=60378, Alt^2=60031) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU347PrimeRepresentationDim120408CasimirDynkinBridge

/-- Theorem 1: Exact SU(347) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su347_dim_decomposition :
    347 * 347 = 120408 + 1 ∧ 347 * 347 = 60378 + 60031 ∧ 60378 = 347 * (347 + 1) / 2 ∧ 60031 = 347 * (347 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(347) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su347_casimir_dynkin_sum_rule :
    60378 * (2 * (347 + 2) * (347 - 1)) + 60031 * (2 * (347 - 2) * (347 + 1)) = 2 * 347 * 347 * 120408 ∧
    2 * 347 * 347 * 120408 = 28996413744 := by
  decide

/-- Theorem 3: Exact SU(347) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su347_casimir_hierarchy :
    120408 < 2 * (347 - 2) * (347 + 1) ∧ 2 * (347 - 2) * (347 + 1) < 2 * 347 * 347 ∧
    2 * 347 * 347 < 2 * (347 + 2) * (347 - 1) := by
  decide

end D4DiscreteDiscrete4DSU347PrimeRepresentationDim120408CasimirDynkinBridge
