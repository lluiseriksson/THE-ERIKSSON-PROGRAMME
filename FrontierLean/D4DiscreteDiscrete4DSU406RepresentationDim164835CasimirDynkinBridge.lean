/-
  D4DiscreteDiscrete4DSU406RepresentationDim164835CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(406) representation dimensions (adj=164835, Sym^2=82621, Alt^2=82215) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU406RepresentationDim164835CasimirDynkinBridge

/-- Theorem 1: Exact SU(406) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su406_dim_decomposition :
    406 * 406 = 164835 + 1 ∧ 406 * 406 = 82621 + 82215 ∧ 82621 = 406 * (406 + 1) / 2 ∧ 82215 = 406 * (406 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(406) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su406_casimir_dynkin_sum_rule :
    82621 * (2 * (406 + 2) * (406 - 1)) + 82215 * (2 * (406 - 2) * (406 + 1)) = 2 * 406 * 406 * 164835 ∧
    2 * 406 * 406 * 164835 = 54341484120 := by
  decide

/-- Theorem 3: Exact SU(406) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su406_casimir_hierarchy :
    164835 < 2 * (406 - 2) * (406 + 1) ∧ 2 * (406 - 2) * (406 + 1) < 2 * 406 * 406 ∧
    2 * 406 * 406 < 2 * (406 + 2) * (406 - 1) := by
  decide

end D4DiscreteDiscrete4DSU406RepresentationDim164835CasimirDynkinBridge
