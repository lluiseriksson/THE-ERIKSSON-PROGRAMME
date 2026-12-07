/-
  D4DiscreteDiscrete4DSU291RepresentationDim84680CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(291) representation dimensions (adj=84680, Sym^2=42486, Alt^2=42195) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU291RepresentationDim84680CasimirDynkinBridge

/-- Theorem 1: Exact SU(291) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su291_dim_decomposition :
    291 * 291 = 84680 + 1 ∧ 291 * 291 = 42486 + 42195 ∧ 42486 = 291 * (291 + 1) / 2 ∧ 42195 = 291 * (291 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(291) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su291_casimir_dynkin_sum_rule :
    42486 * (2 * (291 + 2) * (291 - 1)) + 42195 * (2 * (291 - 2) * (291 + 1)) = 2 * 291 * 291 * 84680 ∧
    2 * 291 * 291 * 84680 = 14341574160 := by
  decide

/-- Theorem 3: Exact SU(291) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su291_casimir_hierarchy :
    84680 < 2 * (291 - 2) * (291 + 1) ∧ 2 * (291 - 2) * (291 + 1) < 2 * 291 * 291 ∧
    2 * 291 * 291 < 2 * (291 + 2) * (291 - 1) := by
  decide

end D4DiscreteDiscrete4DSU291RepresentationDim84680CasimirDynkinBridge
