/-
  D4DiscreteDiscrete4DSU421RepresentationDim177240CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(421) representation dimensions (adj=177240, Sym^2=88831, Alt^2=88410) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU421RepresentationDim177240CasimirDynkinBridge

/-- Theorem 1: Exact SU(421) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su421_dim_decomposition :
    421 * 421 = 177240 + 1 ∧ 421 * 421 = 88831 + 88410 ∧ 88831 = 421 * (421 + 1) / 2 ∧ 88410 = 421 * (421 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(421) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su421_casimir_dynkin_sum_rule :
    88831 * (2 * (421 + 2) * (421 - 1)) + 88410 * (2 * (421 - 2) * (421 + 1)) = 2 * 421 * 421 * 177240 ∧
    2 * 421 * 421 * 177240 = 62828389680 := by
  decide

/-- Theorem 3: Exact SU(421) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su421_casimir_hierarchy :
    177240 < 2 * (421 - 2) * (421 + 1) ∧ 2 * (421 - 2) * (421 + 1) < 2 * 421 * 421 ∧
    2 * 421 * 421 < 2 * (421 + 2) * (421 - 1) := by
  decide

end D4DiscreteDiscrete4DSU421RepresentationDim177240CasimirDynkinBridge
