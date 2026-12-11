/-
  D4DiscreteDiscrete4DSU405RepresentationDim164024CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(405) representation dimensions (adj=164024, Sym^2=82215, Alt^2=81810) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU405RepresentationDim164024CasimirDynkinBridge

/-- Theorem 1: Exact SU(405) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su405_dim_decomposition :
    405 * 405 = 164024 + 1 ∧ 405 * 405 = 82215 + 81810 ∧ 82215 = 405 * (405 + 1) / 2 ∧ 81810 = 405 * (405 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(405) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su405_casimir_dynkin_sum_rule :
    82215 * (2 * (405 + 2) * (405 - 1)) + 81810 * (2 * (405 - 2) * (405 + 1)) = 2 * 405 * 405 * 164024 ∧
    2 * 405 * 405 * 164024 = 53808073200 := by
  decide

/-- Theorem 3: Exact SU(405) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su405_casimir_hierarchy :
    164024 < 2 * (405 - 2) * (405 + 1) ∧ 2 * (405 - 2) * (405 + 1) < 2 * 405 * 405 ∧
    2 * 405 * 405 < 2 * (405 + 2) * (405 - 1) := by
  decide

end D4DiscreteDiscrete4DSU405RepresentationDim164024CasimirDynkinBridge
