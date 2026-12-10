/-
  D4DiscreteDiscrete4DSU375RepresentationDim140624CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(375) representation dimensions (adj=140624, Sym^2=70500, Alt^2=70125) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU375RepresentationDim140624CasimirDynkinBridge

/-- Theorem 1: Exact SU(375) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su375_dim_decomposition :
    375 * 375 = 140624 + 1 ∧ 375 * 375 = 70500 + 70125 ∧ 70500 = 375 * (375 + 1) / 2 ∧ 70125 = 375 * (375 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(375) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su375_casimir_dynkin_sum_rule :
    70500 * (2 * (375 + 2) * (375 - 1)) + 70125 * (2 * (375 - 2) * (375 + 1)) = 2 * 375 * 375 * 140624 ∧
    2 * 375 * 375 * 140624 = 39550500000 := by
  decide

/-- Theorem 3: Exact SU(375) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su375_casimir_hierarchy :
    140624 < 2 * (375 - 2) * (375 + 1) ∧ 2 * (375 - 2) * (375 + 1) < 2 * 375 * 375 ∧
    2 * 375 * 375 < 2 * (375 + 2) * (375 - 1) := by
  decide

end D4DiscreteDiscrete4DSU375RepresentationDim140624CasimirDynkinBridge
