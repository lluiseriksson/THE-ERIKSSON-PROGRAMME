/-
  D4DiscreteDiscrete4DSU531RepresentationDim281960CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(531) representation dimensions (adj=281960, Sym^2=141246, Alt^2=140715) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU531RepresentationDim281960CasimirDynkinBridge

/-- Theorem 1: Exact SU(531) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su531_dim_decomposition :
    531 * 531 = 281960 + 1 ∧ 531 * 531 = 141246 + 140715 ∧ 141246 = 531 * (531 + 1) / 2 ∧ 140715 = 531 * (531 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(531) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su531_casimir_dynkin_sum_rule :
    141246 * (2 * (531 + 2) * (531 - 1)) + 140715 * (2 * (531 - 2) * (531 + 1)) = 2 * 531 * 531 * 281960 ∧
    2 * 531 * 531 * 281960 = 159003447120 := by
  decide

/-- Theorem 3: Exact SU(531) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su531_casimir_hierarchy :
    281960 < 2 * (531 - 2) * (531 + 1) ∧ 2 * (531 - 2) * (531 + 1) < 2 * 531 * 531 ∧
    2 * 531 * 531 < 2 * (531 + 2) * (531 - 1) := by
  decide

end D4DiscreteDiscrete4DSU531RepresentationDim281960CasimirDynkinBridge
