/-
  D4DiscreteDiscrete4DSU436RepresentationDim190095CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(436) representation dimensions (adj=190095, Sym^2=95266, Alt^2=94830) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU436RepresentationDim190095CasimirDynkinBridge

/-- Theorem 1: Exact SU(436) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su436_dim_decomposition :
    436 * 436 = 190095 + 1 ∧ 436 * 436 = 95266 + 94830 ∧ 95266 = 436 * (436 + 1) / 2 ∧ 94830 = 436 * (436 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(436) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su436_casimir_dynkin_sum_rule :
    95266 * (2 * (436 + 2) * (436 - 1)) + 94830 * (2 * (436 - 2) * (436 + 1)) = 2 * 436 * 436 * 190095 ∧
    2 * 436 * 436 * 190095 = 72272598240 := by
  decide

/-- Theorem 3: Exact SU(436) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su436_casimir_hierarchy :
    190095 < 2 * (436 - 2) * (436 + 1) ∧ 2 * (436 - 2) * (436 + 1) < 2 * 436 * 436 ∧
    2 * 436 * 436 < 2 * (436 + 2) * (436 - 1) := by
  decide

end D4DiscreteDiscrete4DSU436RepresentationDim190095CasimirDynkinBridge
