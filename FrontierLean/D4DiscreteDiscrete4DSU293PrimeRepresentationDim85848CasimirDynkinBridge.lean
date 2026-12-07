/-
  D4DiscreteDiscrete4DSU293PrimeRepresentationDim85848CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(293) representation dimensions (adj=85848, Sym^2=43071, Alt^2=42778) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU293PrimeRepresentationDim85848CasimirDynkinBridge

/-- Theorem 1: Exact SU(293) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su293_dim_decomposition :
    293 * 293 = 85848 + 1 ∧ 293 * 293 = 43071 + 42778 ∧ 43071 = 293 * (293 + 1) / 2 ∧ 42778 = 293 * (293 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(293) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su293_casimir_dynkin_sum_rule :
    43071 * (2 * (293 + 2) * (293 - 1)) + 42778 * (2 * (293 - 2) * (293 + 1)) = 2 * 293 * 293 * 85848 ∧
    2 * 293 * 293 * 85848 = 14739929904 := by
  decide

/-- Theorem 3: Exact SU(293) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su293_casimir_hierarchy :
    85848 < 2 * (293 - 2) * (293 + 1) ∧ 2 * (293 - 2) * (293 + 1) < 2 * 293 * 293 ∧
    2 * 293 * 293 < 2 * (293 + 2) * (293 - 1) := by
  decide

end D4DiscreteDiscrete4DSU293PrimeRepresentationDim85848CasimirDynkinBridge
