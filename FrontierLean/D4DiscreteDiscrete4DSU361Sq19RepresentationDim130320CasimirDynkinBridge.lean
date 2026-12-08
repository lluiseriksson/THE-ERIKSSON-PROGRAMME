/-
  D4DiscreteDiscrete4DSU361Sq19RepresentationDim130320CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(361) representation dimensions (adj=130320, Sym^2=65341, Alt^2=64980) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU361Sq19RepresentationDim130320CasimirDynkinBridge

/-- Theorem 1: Exact SU(361) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su361_dim_decomposition :
    361 * 361 = 130320 + 1 ∧ 361 * 361 = 65341 + 64980 ∧ 65341 = 361 * (361 + 1) / 2 ∧ 64980 = 361 * (361 - 1) / 2 ∧
    19 * 19 = 361 ∧ 130320 = 5430 * 24 := by
  decide

/-- Theorem 2: Exact SU(361) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su361_casimir_dynkin_sum_rule :
    65341 * (2 * (361 + 2) * (361 - 1)) + 64980 * (2 * (361 - 2) * (361 + 1)) = 2 * 361 * 361 * 130320 ∧
    2 * 361 * 361 * 130320 = 33966865440 := by
  decide

/-- Theorem 3: Exact SU(361) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su361_casimir_hierarchy :
    130320 < 2 * (361 - 2) * (361 + 1) ∧ 2 * (361 - 2) * (361 + 1) < 2 * 361 * 361 ∧
    2 * 361 * 361 < 2 * (361 + 2) * (361 - 1) := by
  decide

end D4DiscreteDiscrete4DSU361Sq19RepresentationDim130320CasimirDynkinBridge
