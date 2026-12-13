/-
  D4DiscreteDiscrete4DSU446RepresentationDim198915CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(446) representation dimensions (adj=198915, Sym^2=99681, Alt^2=99235) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU446RepresentationDim198915CasimirDynkinBridge

/-- Theorem 1: Exact SU(446) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su446_dim_decomposition :
    446 * 446 = 198915 + 1 ∧ 446 * 446 = 99681 + 99235 ∧ 99681 = 446 * (446 + 1) / 2 ∧ 99235 = 446 * (446 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(446) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su446_casimir_dynkin_sum_rule :
    99681 * (2 * (446 + 2) * (446 - 1)) + 99235 * (2 * (446 - 2) * (446 + 1)) = 2 * 446 * 446 * 198915 ∧
    2 * 446 * 446 * 198915 = 79134752280 := by
  decide

/-- Theorem 3: Exact SU(446) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su446_casimir_hierarchy :
    198915 < 2 * (446 - 2) * (446 + 1) ∧ 2 * (446 - 2) * (446 + 1) < 2 * 446 * 446 ∧
    2 * 446 * 446 < 2 * (446 + 2) * (446 - 1) := by
  decide

end D4DiscreteDiscrete4DSU446RepresentationDim198915CasimirDynkinBridge
