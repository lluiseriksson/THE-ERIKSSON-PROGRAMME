/-
  D4DiscreteDiscrete4DSU402RepresentationDim161603CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(402) representation dimensions (adj=161603, Sym^2=81003, Alt^2=80601) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU402RepresentationDim161603CasimirDynkinBridge

/-- Theorem 1: Exact SU(402) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su402_dim_decomposition :
    402 * 402 = 161603 + 1 ∧ 402 * 402 = 81003 + 80601 ∧ 81003 = 402 * (402 + 1) / 2 ∧ 80601 = 402 * (402 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(402) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su402_casimir_dynkin_sum_rule :
    81003 * (2 * (402 + 2) * (402 - 1)) + 80601 * (2 * (402 - 2) * (402 + 1)) = 2 * 402 * 402 * 161603 ∧
    2 * 402 * 402 * 161603 = 52231382424 := by
  decide

/-- Theorem 3: Exact SU(402) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su402_casimir_hierarchy :
    161603 < 2 * (402 - 2) * (402 + 1) ∧ 2 * (402 - 2) * (402 + 1) < 2 * 402 * 402 ∧
    2 * 402 * 402 < 2 * (402 + 2) * (402 - 1) := by
  decide

end D4DiscreteDiscrete4DSU402RepresentationDim161603CasimirDynkinBridge
