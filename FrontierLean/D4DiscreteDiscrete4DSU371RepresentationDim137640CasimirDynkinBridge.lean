/-
  D4DiscreteDiscrete4DSU371RepresentationDim137640CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(371) representation dimensions (adj=137640, Sym^2=69006, Alt^2=68635) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU371RepresentationDim137640CasimirDynkinBridge

/-- Theorem 1: Exact SU(371) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su371_dim_decomposition :
    371 * 371 = 137640 + 1 ∧ 371 * 371 = 69006 + 68635 ∧ 69006 = 371 * (371 + 1) / 2 ∧ 68635 = 371 * (371 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(371) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su371_casimir_dynkin_sum_rule :
    69006 * (2 * (371 + 2) * (371 - 1)) + 68635 * (2 * (371 - 2) * (371 + 1)) = 2 * 371 * 371 * 137640 ∧
    2 * 371 * 371 * 137640 = 37889814480 := by
  decide

/-- Theorem 3: Exact SU(371) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su371_casimir_hierarchy :
    137640 < 2 * (371 - 2) * (371 + 1) ∧ 2 * (371 - 2) * (371 + 1) < 2 * 371 * 371 ∧
    2 * 371 * 371 < 2 * (371 + 2) * (371 - 1) := by
  decide

end D4DiscreteDiscrete4DSU371RepresentationDim137640CasimirDynkinBridge
