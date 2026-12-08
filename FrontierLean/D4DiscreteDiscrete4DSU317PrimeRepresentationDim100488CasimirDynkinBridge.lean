/-
  D4DiscreteDiscrete4DSU317PrimeRepresentationDim100488CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(317) representation dimensions (adj=100488, Sym^2=50403, Alt^2=50086) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU317PrimeRepresentationDim100488CasimirDynkinBridge

/-- Theorem 1: Exact SU(317) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su317_dim_decomposition :
    317 * 317 = 100488 + 1 ∧ 317 * 317 = 50403 + 50086 ∧ 50403 = 317 * (317 + 1) / 2 ∧ 50086 = 317 * (317 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(317) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su317_casimir_dynkin_sum_rule :
    50403 * (2 * (317 + 2) * (317 - 1)) + 50086 * (2 * (317 - 2) * (317 + 1)) = 2 * 317 * 317 * 100488 ∧
    2 * 317 * 317 * 100488 = 20195877264 := by
  decide

/-- Theorem 3: Exact SU(317) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su317_casimir_hierarchy :
    100488 < 2 * (317 - 2) * (317 + 1) ∧ 2 * (317 - 2) * (317 + 1) < 2 * 317 * 317 ∧
    2 * 317 * 317 < 2 * (317 + 2) * (317 - 1) := by
  decide

end D4DiscreteDiscrete4DSU317PrimeRepresentationDim100488CasimirDynkinBridge
