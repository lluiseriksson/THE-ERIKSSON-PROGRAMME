/-
  D4DiscreteDiscrete4DSU504RepresentationDim254015CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(504) representation dimensions (adj=254015, Sym^2=127260, Alt^2=126756) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU504RepresentationDim254015CasimirDynkinBridge

/-- Theorem 1: Exact SU(504) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su504_dim_decomposition :
    504 * 504 = 254015 + 1 ∧ 504 * 504 = 127260 + 126756 ∧ 127260 = 504 * (504 + 1) / 2 ∧ 126756 = 504 * (504 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(504) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su504_casimir_dynkin_sum_rule :
    127260 * (2 * (504 + 2) * (504 - 1)) + 126756 * (2 * (504 - 2) * (504 + 1)) = 2 * 504 * 504 * 254015 ∧
    2 * 504 * 504 * 254015 = 129047748480 := by
  decide

/-- Theorem 3: Exact SU(504) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su504_casimir_hierarchy :
    254015 < 2 * (504 - 2) * (504 + 1) ∧ 2 * (504 - 2) * (504 + 1) < 2 * 504 * 504 ∧
    2 * 504 * 504 < 2 * (504 + 2) * (504 - 1) := by
  decide

end D4DiscreteDiscrete4DSU504RepresentationDim254015CasimirDynkinBridge
