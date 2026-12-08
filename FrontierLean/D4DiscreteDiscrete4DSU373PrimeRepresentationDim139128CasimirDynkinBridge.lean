/-
  D4DiscreteDiscrete4DSU373PrimeRepresentationDim139128CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(373) representation dimensions (adj=139128, Sym^2=69751, Alt^2=69378) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU373PrimeRepresentationDim139128CasimirDynkinBridge

/-- Theorem 1: Exact SU(373) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su373_dim_decomposition :
    373 * 373 = 139128 + 1 ∧ 373 * 373 = 69751 + 69378 ∧ 69751 = 373 * (373 + 1) / 2 ∧ 69378 = 373 * (373 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(373) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su373_casimir_dynkin_sum_rule :
    69751 * (2 * (373 + 2) * (373 - 1)) + 69378 * (2 * (373 - 2) * (373 + 1)) = 2 * 373 * 373 * 139128 ∧
    2 * 373 * 373 * 139128 = 38713479024 := by
  decide

/-- Theorem 3: Exact SU(373) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su373_casimir_hierarchy :
    139128 < 2 * (373 - 2) * (373 + 1) ∧ 2 * (373 - 2) * (373 + 1) < 2 * 373 * 373 ∧
    2 * 373 * 373 < 2 * (373 + 2) * (373 - 1) := by
  decide

end D4DiscreteDiscrete4DSU373PrimeRepresentationDim139128CasimirDynkinBridge
