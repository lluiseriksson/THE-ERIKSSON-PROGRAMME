/-
  D4DiscreteDiscrete4DSU487RepresentationDim237168CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(487) representation dimensions (adj=237168, Sym^2=118828, Alt^2=118341) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU487RepresentationDim237168CasimirDynkinBridge

/-- Theorem 1: Exact SU(487) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su487_dim_decomposition :
    487 * 487 = 237168 + 1 ∧ 487 * 487 = 118828 + 118341 ∧ 118828 = 487 * (487 + 1) / 2 ∧ 118341 = 487 * (487 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(487) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su487_casimir_dynkin_sum_rule :
    118828 * (2 * (487 + 2) * (487 - 1)) + 118341 * (2 * (487 - 2) * (487 + 1)) = 2 * 487 * 487 * 237168 ∧
    2 * 487 * 487 * 237168 = 112497794784 := by
  decide

/-- Theorem 3: Exact SU(487) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su487_casimir_hierarchy :
    237168 < 2 * (487 - 2) * (487 + 1) ∧ 2 * (487 - 2) * (487 + 1) < 2 * 487 * 487 ∧
    2 * 487 * 487 < 2 * (487 + 2) * (487 - 1) := by
  decide

end D4DiscreteDiscrete4DSU487RepresentationDim237168CasimirDynkinBridge
