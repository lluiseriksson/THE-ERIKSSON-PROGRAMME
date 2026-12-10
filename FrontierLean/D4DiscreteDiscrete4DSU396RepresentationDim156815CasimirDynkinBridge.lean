/-
  D4DiscreteDiscrete4DSU396RepresentationDim156815CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(396) representation dimensions (adj=156815, Sym^2=78606, Alt^2=78210) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU396RepresentationDim156815CasimirDynkinBridge

/-- Theorem 1: Exact SU(396) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su396_dim_decomposition :
    396 * 396 = 156815 + 1 ∧ 396 * 396 = 78606 + 78210 ∧ 78606 = 396 * (396 + 1) / 2 ∧ 78210 = 396 * (396 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(396) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su396_casimir_dynkin_sum_rule :
    78606 * (2 * (396 + 2) * (396 - 1)) + 78210 * (2 * (396 - 2) * (396 + 1)) = 2 * 396 * 396 * 156815 ∧
    2 * 396 * 396 * 156815 = 49182202080 := by
  decide

/-- Theorem 3: Exact SU(396) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su396_casimir_hierarchy :
    156815 < 2 * (396 - 2) * (396 + 1) ∧ 2 * (396 - 2) * (396 + 1) < 2 * 396 * 396 ∧
    2 * 396 * 396 < 2 * (396 + 2) * (396 - 1) := by
  decide

end D4DiscreteDiscrete4DSU396RepresentationDim156815CasimirDynkinBridge
