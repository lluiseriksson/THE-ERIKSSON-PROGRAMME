/-
  D4DiscreteDiscrete4DSU399RepresentationDim159200CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(399) representation dimensions (adj=159200, Sym^2=79800, Alt^2=79401) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU399RepresentationDim159200CasimirDynkinBridge

/-- Theorem 1: Exact SU(399) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su399_dim_decomposition :
    399 * 399 = 159200 + 1 ∧ 399 * 399 = 79800 + 79401 ∧ 79800 = 399 * (399 + 1) / 2 ∧ 79401 = 399 * (399 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(399) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su399_casimir_dynkin_sum_rule :
    79800 * (2 * (399 + 2) * (399 - 1)) + 79401 * (2 * (399 - 2) * (399 + 1)) = 2 * 399 * 399 * 159200 ∧
    2 * 399 * 399 * 159200 = 50689598400 := by
  decide

/-- Theorem 3: Exact SU(399) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su399_casimir_hierarchy :
    159200 < 2 * (399 - 2) * (399 + 1) ∧ 2 * (399 - 2) * (399 + 1) < 2 * 399 * 399 ∧
    2 * 399 * 399 < 2 * (399 + 2) * (399 - 1) := by
  decide

end D4DiscreteDiscrete4DSU399RepresentationDim159200CasimirDynkinBridge
