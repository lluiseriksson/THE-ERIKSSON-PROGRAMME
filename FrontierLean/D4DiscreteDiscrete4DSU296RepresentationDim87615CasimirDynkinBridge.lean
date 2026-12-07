/-
  D4DiscreteDiscrete4DSU296RepresentationDim87615CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(296) representation dimensions (adj=87615, Sym^2=43956, Alt^2=43660) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU296RepresentationDim87615CasimirDynkinBridge

/-- Theorem 1: Exact SU(296) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su296_dim_decomposition :
    296 * 296 = 87615 + 1 ∧ 296 * 296 = 43956 + 43660 ∧ 43956 = 296 * (296 + 1) / 2 ∧ 43660 = 296 * (296 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(296) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su296_casimir_dynkin_sum_rule :
    43956 * (2 * (296 + 2) * (296 - 1)) + 43660 * (2 * (296 - 2) * (296 + 1)) = 2 * 296 * 296 * 87615 ∧
    2 * 296 * 296 * 87615 = 15352951680 := by
  decide

/-- Theorem 3: Exact SU(296) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su296_casimir_hierarchy :
    87615 < 2 * (296 - 2) * (296 + 1) ∧ 2 * (296 - 2) * (296 + 1) < 2 * 296 * 296 ∧
    2 * 296 * 296 < 2 * (296 + 2) * (296 - 1) := by
  decide

end D4DiscreteDiscrete4DSU296RepresentationDim87615CasimirDynkinBridge
