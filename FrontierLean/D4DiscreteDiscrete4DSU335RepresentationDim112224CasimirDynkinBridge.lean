/-
  D4DiscreteDiscrete4DSU335RepresentationDim112224CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(335) representation dimensions (adj=112224, Sym^2=56280, Alt^2=55945) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU335RepresentationDim112224CasimirDynkinBridge

/-- Theorem 1: Exact SU(335) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su335_dim_decomposition :
    335 * 335 = 112224 + 1 ∧ 335 * 335 = 56280 + 55945 ∧ 56280 = 335 * (335 + 1) / 2 ∧ 55945 = 335 * (335 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(335) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su335_casimir_dynkin_sum_rule :
    56280 * (2 * (335 + 2) * (335 - 1)) + 55945 * (2 * (335 - 2) * (335 + 1)) = 2 * 335 * 335 * 112224 ∧
    2 * 335 * 335 * 112224 = 25188676800 := by
  decide

/-- Theorem 3: Exact SU(335) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su335_casimir_hierarchy :
    112224 < 2 * (335 - 2) * (335 + 1) ∧ 2 * (335 - 2) * (335 + 1) < 2 * 335 * 335 ∧
    2 * 335 * 335 < 2 * (335 + 2) * (335 - 1) := by
  decide

end D4DiscreteDiscrete4DSU335RepresentationDim112224CasimirDynkinBridge
