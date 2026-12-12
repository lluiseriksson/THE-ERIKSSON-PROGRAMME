/-
  D4DiscreteDiscrete4DSU411RepresentationDim168920CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(411) representation dimensions (adj=168920, Sym^2=84666, Alt^2=84255) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU411RepresentationDim168920CasimirDynkinBridge

/-- Theorem 1: Exact SU(411) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su411_dim_decomposition :
    411 * 411 = 168920 + 1 ∧ 411 * 411 = 84666 + 84255 ∧ 84666 = 411 * (411 + 1) / 2 ∧ 84255 = 411 * (411 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(411) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su411_casimir_dynkin_sum_rule :
    84666 * (2 * (411 + 2) * (411 - 1)) + 84255 * (2 * (411 - 2) * (411 + 1)) = 2 * 411 * 411 * 168920 ∧
    2 * 411 * 411 * 168920 = 57068270640 := by
  decide

/-- Theorem 3: Exact SU(411) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su411_casimir_hierarchy :
    168920 < 2 * (411 - 2) * (411 + 1) ∧ 2 * (411 - 2) * (411 + 1) < 2 * 411 * 411 ∧
    2 * 411 * 411 < 2 * (411 + 2) * (411 - 1) := by
  decide

end D4DiscreteDiscrete4DSU411RepresentationDim168920CasimirDynkinBridge
