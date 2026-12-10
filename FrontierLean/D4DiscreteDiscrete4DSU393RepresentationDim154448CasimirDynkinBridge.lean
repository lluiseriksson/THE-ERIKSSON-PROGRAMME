/-
  D4DiscreteDiscrete4DSU393RepresentationDim154448CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(393) representation dimensions (adj=154448, Sym^2=77421, Alt^2=77028) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU393RepresentationDim154448CasimirDynkinBridge

/-- Theorem 1: Exact SU(393) fundamental tensor decomposition N^2 = adj + 1 = Sym^2 + Alt^2 (0 axioms). -/
theorem su393_dim_decomposition :
    393 * 393 = 154448 + 1 ∧ 393 * 393 = 77421 + 77028 ∧ 77421 = 393 * (393 + 1) / 2 ∧ 77028 = 393 * (393 - 1) / 2 := by
  decide

/-- Theorem 2: Exact SU(393) Casimir-Dynkin sum rule on fund x fund (0 axioms). -/
theorem su393_casimir_dynkin_sum_rule :
    77421 * (2 * (393 + 2) * (393 - 1)) + 77028 * (2 * (393 - 2) * (393 + 1)) = 2 * 393 * 393 * 154448 ∧
    2 * 393 * 393 * 154448 = 47708678304 := by
  decide

/-- Theorem 3: Exact SU(393) Casimir hierarchy C_2(fund) < C_2(Alt^2) < C_2(adj) < C_2(Sym^2) (0 axioms). -/
theorem su393_casimir_hierarchy :
    154448 < 2 * (393 - 2) * (393 + 1) ∧ 2 * (393 - 2) * (393 + 1) < 2 * 393 * 393 ∧
    2 * 393 * 393 < 2 * (393 + 2) * (393 - 1) := by
  decide

end D4DiscreteDiscrete4DSU393RepresentationDim154448CasimirDynkinBridge
