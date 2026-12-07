/-
  D4DiscreteDiscrete4DSU297RepresentationDim88208CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(297) representation dimensions (adj=88208, Sym^2=44253, Alt^2=43956) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU297RepresentationDim88208CasimirDynkinBridge

/-- Theorem 1: Exact SU(297) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su297_dim_decomposition :
    297 * 297 = 88208 + 1 ∧ 297 * 297 = 44253 + 43956 ∧ 44253 = 297 * (297 + 1) / 2 ∧ 43956 = 297 * (297 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(297) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su297_casimir_dynkin_sum_rule :
    44253 * (2 * (297 + 2) * (297 - 1)) + 43956 * (2 * (297 - 2) * (297 + 1)) = 2 * 297 * 297 * 88208 ∧
    2 * 297 * 297 * 88208 = 15561478944 := by
  decide

/-- Theorem 3: Exact SU(297) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su297_casimir_hierarchy :
    88208 < 2 * (297 - 2) * (297 + 1) ∧ 2 * (297 - 2) * (297 + 1) < 2 * 297 * 297 ∧
    2 * 297 * 297 < 2 * (297 + 2) * (297 - 1) := by
  decide

end D4DiscreteDiscrete4DSU297RepresentationDim88208CasimirDynkinBridge
