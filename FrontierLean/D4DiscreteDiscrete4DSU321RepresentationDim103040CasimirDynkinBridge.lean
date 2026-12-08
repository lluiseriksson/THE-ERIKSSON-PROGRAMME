/-
  D4DiscreteDiscrete4DSU321RepresentationDim103040CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(321) representation dimensions (adj=103040, Sym^2=51681, Alt^2=51360) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU321RepresentationDim103040CasimirDynkinBridge

/-- Theorem 1: Exact SU(321) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su321_dim_decomposition :
    321 * 321 = 103040 + 1 ∧ 321 * 321 = 51681 + 51360 ∧ 51681 = 321 * (321 + 1) / 2 ∧ 51360 = 321 * (321 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(321) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su321_casimir_dynkin_sum_rule :
    51681 * (2 * (321 + 2) * (321 - 1)) + 51360 * (2 * (321 - 2) * (321 + 1)) = 2 * 321 * 321 * 103040 ∧
    2 * 321 * 321 * 103040 = 21234689280 := by
  decide

/-- Theorem 3: Exact SU(321) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su321_casimir_hierarchy :
    103040 < 2 * (321 - 2) * (321 + 1) ∧ 2 * (321 - 2) * (321 + 1) < 2 * 321 * 321 ∧
    2 * 321 * 321 < 2 * (321 + 2) * (321 - 1) := by
  decide

end D4DiscreteDiscrete4DSU321RepresentationDim103040CasimirDynkinBridge
