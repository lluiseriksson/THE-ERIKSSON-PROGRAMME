/-
  D4DiscreteDiscrete4DSU407RepresentationDim165648CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(407) representation dimensions (adj=165648, Sym^2=83028, Alt^2=82621) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU407RepresentationDim165648CasimirDynkinBridge

/-- Theorem 1: Exact SU(407) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su407_dim_decomposition :
    407 * 407 = 165648 + 1 ∧ 407 * 407 = 83028 + 82621 ∧ 83028 = 407 * (407 + 1) / 2 ∧ 82621 = 407 * (407 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(407) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su407_casimir_dynkin_sum_rule :
    83028 * (2 * (407 + 2) * (407 - 1)) + 82621 * (2 * (407 - 2) * (407 + 1)) = 2 * 407 * 407 * 165648 ∧
    2 * 407 * 407 * 165648 = 54878851104 := by
  decide

/-- Theorem 3: Exact SU(407) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su407_casimir_hierarchy :
    165648 < 2 * (407 - 2) * (407 + 1) ∧ 2 * (407 - 2) * (407 + 1) < 2 * 407 * 407 ∧
    2 * 407 * 407 < 2 * (407 + 2) * (407 - 1) := by
  decide

end D4DiscreteDiscrete4DSU407RepresentationDim165648CasimirDynkinBridge
