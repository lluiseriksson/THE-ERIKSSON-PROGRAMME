/-
  D4DiscreteDiscrete4DSU462RepresentationDim213443CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(462) representation dimensions (adj=213443, Sym^2=106953, Alt^2=106491) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU462RepresentationDim213443CasimirDynkinBridge

/-- Theorem 1: Exact SU(462) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su462_dim_decomposition :
    462 * 462 = 213443 + 1 ∧ 462 * 462 = 106953 + 106491 ∧ 106953 = 462 * (462 + 1) / 2 ∧ 106491 = 462 * (462 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(462) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su462_casimir_dynkin_sum_rule :
    106953 * (2 * (462 + 2) * (462 - 1)) + 106491 * (2 * (462 - 2) * (462 + 1)) = 2 * 462 * 462 * 213443 ∧
    2 * 462 * 462 * 213443 = 91116255384 := by
  decide

/-- Theorem 3: Exact SU(462) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su462_casimir_hierarchy :
    213443 < 2 * (462 - 2) * (462 + 1) ∧ 2 * (462 - 2) * (462 + 1) < 2 * 462 * 462 ∧
    2 * 462 * 462 < 2 * (462 + 2) * (462 - 1) := by
  decide

end D4DiscreteDiscrete4DSU462RepresentationDim213443CasimirDynkinBridge
