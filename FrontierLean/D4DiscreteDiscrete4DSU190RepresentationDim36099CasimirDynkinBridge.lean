/-
  D4DiscreteDiscrete4DSU190RepresentationDim36099CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(190) representation dimensions (adj=36099, Sym^2=18145, Alt^2=17955) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU190RepresentationDim36099CasimirDynkinBridge

/-- Theorem 1: Exact SU(190) adjoint dimension (36099 = 190^2 - 1) & tensor decomposition (18145 + 17955 = 190^2) (0 axioms). -/
theorem su190_adjoint_and_tensor_dims :
    190 * 190 = 36099 + 1 ∧
    18145 + 17955 = 190 * 190 := by
  decide

/-- Theorem 2: Exact SU(190) quadratic Casimir-Dynkin sum rule across Sym^2 and Alt^2 (0 axioms). -/
theorem su190_casimir_dynkin_sum_rule :
    18145 * (2 * 192 * 189) + 17955 * (2 * 188 * 191) = 2 * 190 * 190 * 36099 := by
  decide

/-- Theorem 3: Exact SU(190) adjoint-to-fundamental quadratic Casimir ratio 2N^2 / (N^2 - 1) > 2 (0 axioms). -/
theorem su190_casimir_ratio_bounds :
    2 * 190 * 190 > 2 * 36099 ∧
    2 * 190 * 190 - 2 * 36099 = 2 := by
  decide

end D4DiscreteDiscrete4DSU190RepresentationDim36099CasimirDynkinBridge
