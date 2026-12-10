/-
  D4DiscreteDiscrete4DSU391RepresentationDim152880CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(391) representation dimensions (adj=152880, Sym^2=76636, Alt^2=76245) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU391RepresentationDim152880CasimirDynkinBridge

/-- Theorem 1: Exact SU(391) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su391_dim_decomposition :
    391 * 391 = 152880 + 1 ∧ 391 * 391 = 76636 + 76245 ∧ 76636 = 391 * (391 + 1) / 2 ∧ 76245 = 391 * (391 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(391) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su391_casimir_dynkin_sum_rule :
    76636 * (2 * (391 + 2) * (391 - 1)) + 76245 * (2 * (391 - 2) * (391 + 1)) = 2 * 391 * 391 * 152880 ∧
    2 * 391 * 391 * 152880 = 46744894560 := by
  decide

/-- Theorem 3: Exact SU(391) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su391_casimir_hierarchy :
    152880 < 2 * (391 - 2) * (391 + 1) ∧ 2 * (391 - 2) * (391 + 1) < 2 * 391 * 391 ∧
    2 * 391 * 391 < 2 * (391 + 2) * (391 - 1) := by
  decide

end D4DiscreteDiscrete4DSU391RepresentationDim152880CasimirDynkinBridge
