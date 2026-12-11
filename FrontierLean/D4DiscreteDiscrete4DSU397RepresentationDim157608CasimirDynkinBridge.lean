/-
  D4DiscreteDiscrete4DSU397RepresentationDim157608CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(397) representation dimensions (adj=157608, Sym^2=79003, Alt^2=78606) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU397RepresentationDim157608CasimirDynkinBridge

/-- Theorem 1: Exact SU(397) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su397_dim_decomposition :
    397 * 397 = 157608 + 1 ∧ 397 * 397 = 79003 + 78606 ∧ 79003 = 397 * (397 + 1) / 2 ∧ 78606 = 397 * (397 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(397) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su397_casimir_dynkin_sum_rule :
    79003 * (2 * (397 + 2) * (397 - 1)) + 78606 * (2 * (397 - 2) * (397 + 1)) = 2 * 397 * 397 * 157608 ∧
    2 * 397 * 397 * 157608 = 49680878544 := by
  decide

/-- Theorem 3: Exact SU(397) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su397_casimir_hierarchy :
    157608 < 2 * (397 - 2) * (397 + 1) ∧ 2 * (397 - 2) * (397 + 1) < 2 * 397 * 397 ∧
    2 * 397 * 397 < 2 * (397 + 2) * (397 - 1) := by
  decide

end D4DiscreteDiscrete4DSU397RepresentationDim157608CasimirDynkinBridge
