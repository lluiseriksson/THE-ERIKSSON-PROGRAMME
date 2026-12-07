/-
  D4DiscreteDiscrete4DSU301RepresentationDim90600CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(301) representation dimensions (adj=90600, Sym^2=45451, Alt^2=45150) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU301RepresentationDim90600CasimirDynkinBridge

/-- Theorem 1: Exact SU(301) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su301_dim_decomposition :
    301 * 301 = 90600 + 1 ∧ 301 * 301 = 45451 + 45150 ∧ 45451 = 301 * (301 + 1) / 2 ∧ 45150 = 301 * (301 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(301) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su301_casimir_dynkin_sum_rule :
    45451 * (2 * (301 + 2) * (301 - 1)) + 45150 * (2 * (301 - 2) * (301 + 1)) = 2 * 301 * 301 * 90600 ∧
    2 * 301 * 301 * 90600 = 16416901200 := by
  decide

/-- Theorem 3: Exact SU(301) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su301_casimir_hierarchy :
    90600 < 2 * (301 - 2) * (301 + 1) ∧ 2 * (301 - 2) * (301 + 1) < 2 * 301 * 301 ∧
    2 * 301 * 301 < 2 * (301 + 2) * (301 - 1) := by
  decide

end D4DiscreteDiscrete4DSU301RepresentationDim90600CasimirDynkinBridge
