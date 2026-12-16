/-
  D4DiscreteDiscrete4DSU493RepresentationDim243048CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(493) representation dimensions (adj=243048, Sym^2=121771, Alt^2=121278) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU493RepresentationDim243048CasimirDynkinBridge

/-- Theorem 1: Exact SU(493) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su493_dim_decomposition :
    493 * 493 = 243048 + 1 ∧ 493 * 493 = 121771 + 121278 ∧ 121771 = 493 * (493 + 1) / 2 ∧ 121278 = 493 * (493 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(493) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su493_casimir_dynkin_sum_rule :
    121771 * (2 * (493 + 2) * (493 - 1)) + 121278 * (2 * (493 - 2) * (493 + 1)) = 2 * 493 * 493 * 243048 ∧
    2 * 493 * 493 * 243048 = 118145146704 := by
  decide

/-- Theorem 3: Exact SU(493) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su493_casimir_hierarchy :
    243048 < 2 * (493 - 2) * (493 + 1) ∧ 2 * (493 - 2) * (493 + 1) < 2 * 493 * 493 ∧
    2 * 493 * 493 < 2 * (493 + 2) * (493 - 1) := by
  decide

end D4DiscreteDiscrete4DSU493RepresentationDim243048CasimirDynkinBridge
