/-
  D4DiscreteDiscrete4DSU417RepresentationDim173888CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(417) representation dimensions (adj=173888, Sym^2=87153, Alt^2=86736) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU417RepresentationDim173888CasimirDynkinBridge

/-- Theorem 1: Exact SU(417) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su417_dim_decomposition :
    417 * 417 = 173888 + 1 ∧ 417 * 417 = 87153 + 86736 ∧ 87153 = 417 * (417 + 1) / 2 ∧ 86736 = 417 * (417 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(417) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su417_casimir_dynkin_sum_rule :
    87153 * (2 * (417 + 2) * (417 - 1)) + 86736 * (2 * (417 - 2) * (417 + 1)) = 2 * 417 * 417 * 173888 ∧
    2 * 417 * 417 * 173888 = 60474420864 := by
  decide

/-- Theorem 3: Exact SU(417) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su417_casimir_hierarchy :
    173888 < 2 * (417 - 2) * (417 + 1) ∧ 2 * (417 - 2) * (417 + 1) < 2 * 417 * 417 ∧
    2 * 417 * 417 < 2 * (417 + 2) * (417 - 1) := by
  decide

end D4DiscreteDiscrete4DSU417RepresentationDim173888CasimirDynkinBridge
