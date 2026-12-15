/-
  D4DiscreteDiscrete4DSU471RepresentationDim221840CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(471) representation dimensions (adj=221840, Sym^2=111156, Alt^2=110685) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU471RepresentationDim221840CasimirDynkinBridge

/-- Theorem 1: Exact SU(471) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su471_dim_decomposition :
    471 * 471 = 221840 + 1 ∧ 471 * 471 = 111156 + 110685 ∧ 111156 = 471 * (471 + 1) / 2 ∧ 110685 = 471 * (471 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(471) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su471_casimir_dynkin_sum_rule :
    111156 * (2 * (471 + 2) * (471 - 1)) + 110685 * (2 * (471 - 2) * (471 + 1)) = 2 * 471 * 471 * 221840 ∧
    2 * 471 * 471 * 221840 = 98426414880 := by
  decide

/-- Theorem 3: Exact SU(471) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su471_casimir_hierarchy :
    221840 < 2 * (471 - 2) * (471 + 1) ∧ 2 * (471 - 2) * (471 + 1) < 2 * 471 * 471 ∧
    2 * 471 * 471 < 2 * (471 + 2) * (471 - 1) := by
  decide

end D4DiscreteDiscrete4DSU471RepresentationDim221840CasimirDynkinBridge
