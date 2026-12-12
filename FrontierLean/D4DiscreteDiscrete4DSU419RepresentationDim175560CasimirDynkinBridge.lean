/-
  D4DiscreteDiscrete4DSU419RepresentationDim175560CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(419) representation dimensions (adj=175560, Sym^2=87990, Alt^2=87571) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU419RepresentationDim175560CasimirDynkinBridge

/-- Theorem 1: Exact SU(419) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su419_dim_decomposition :
    419 * 419 = 175560 + 1 ∧ 419 * 419 = 87990 + 87571 ∧ 87990 = 419 * (419 + 1) / 2 ∧ 87571 = 419 * (419 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(419) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su419_casimir_dynkin_sum_rule :
    87990 * (2 * (419 + 2) * (419 - 1)) + 87571 * (2 * (419 - 2) * (419 + 1)) = 2 * 419 * 419 * 175560 ∧
    2 * 419 * 419 * 175560 = 61642978320 := by
  decide

/-- Theorem 3: Exact SU(419) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su419_casimir_hierarchy :
    175560 < 2 * (419 - 2) * (419 + 1) ∧ 2 * (419 - 2) * (419 + 1) < 2 * 419 * 419 ∧
    2 * 419 * 419 < 2 * (419 + 2) * (419 - 1) := by
  decide

end D4DiscreteDiscrete4DSU419RepresentationDim175560CasimirDynkinBridge
