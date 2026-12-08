/-
  D4DiscreteDiscrete4DSU327RepresentationDim106928CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(327) representation dimensions (adj=106928, Sym^2=53628, Alt^2=53301) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU327RepresentationDim106928CasimirDynkinBridge

/-- Theorem 1: Exact SU(327) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su327_dim_decomposition :
    327 * 327 = 106928 + 1 ∧ 327 * 327 = 53628 + 53301 ∧ 53628 = 327 * (327 + 1) / 2 ∧ 53301 = 327 * (327 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(327) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su327_casimir_dynkin_sum_rule :
    53628 * (2 * (327 + 2) * (327 - 1)) + 53301 * (2 * (327 - 2) * (327 + 1)) = 2 * 327 * 327 * 106928 ∧
    2 * 327 * 327 * 106928 = 22867408224 := by
  decide

/-- Theorem 3: Exact SU(327) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su327_casimir_hierarchy :
    106928 < 2 * (327 - 2) * (327 + 1) ∧ 2 * (327 - 2) * (327 + 1) < 2 * 327 * 327 ∧
    2 * 327 * 327 < 2 * (327 + 2) * (327 - 1) := by
  decide

end D4DiscreteDiscrete4DSU327RepresentationDim106928CasimirDynkinBridge
