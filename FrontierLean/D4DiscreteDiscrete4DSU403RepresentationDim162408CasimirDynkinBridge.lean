/-
  D4DiscreteDiscrete4DSU403RepresentationDim162408CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(403) representation dimensions (adj=162408, Sym^2=81406, Alt^2=81003) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU403RepresentationDim162408CasimirDynkinBridge

/-- Theorem 1: Exact SU(403) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su403_dim_decomposition :
    403 * 403 = 162408 + 1 ∧ 403 * 403 = 81406 + 81003 ∧ 81406 = 403 * (403 + 1) / 2 ∧ 81003 = 403 * (403 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(403) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su403_casimir_dynkin_sum_rule :
    81406 * (2 * (403 + 2) * (403 - 1)) + 81003 * (2 * (403 - 2) * (403 + 1)) = 2 * 403 * 403 * 162408 ∧
    2 * 403 * 403 * 162408 = 52753041744 := by
  decide

/-- Theorem 3: Exact SU(403) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su403_casimir_hierarchy :
    162408 < 2 * (403 - 2) * (403 + 1) ∧ 2 * (403 - 2) * (403 + 1) < 2 * 403 * 403 ∧
    2 * 403 * 403 < 2 * (403 + 2) * (403 - 1) := by
  decide

end D4DiscreteDiscrete4DSU403RepresentationDim162408CasimirDynkinBridge
