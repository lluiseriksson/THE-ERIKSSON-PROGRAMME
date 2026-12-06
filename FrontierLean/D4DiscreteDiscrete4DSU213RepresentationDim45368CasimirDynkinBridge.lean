/-
  D4DiscreteDiscrete4DSU213RepresentationDim45368CasimirDynkinBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Exact SU(213) representation dimensions (adj=45368, Sym^2=22791, Alt^2=22578) & Casimir-Dynkin sum rule.
-/

namespace D4DiscreteDiscrete4DSU213RepresentationDim45368CasimirDynkinBridge

/-- Theorem 1: Exact SU(213) adjoint dimension (45368 = 213^2 - 1) & tensor decomposition (22791 + 22578 = 213^2) (0 axioms). -/
theorem su213_adjoint_and_tensor_dims :
    213 * 213 = 45368 + 1 ∧
    22791 + 22578 = 213 * 213 := by
  decide

/-- Theorem 2: Exact SU(213) quadratic Casimir-Dynkin sum rule across Sym^2 and Alt^2 (0 axioms). -/
theorem su213_casimir_dynkin_sum_rule :
    22791 * (2 * 215 * 212) + 22578 * (2 * 211 * 214) = 2 * 213 * 213 * 45368 := by
  decide

/-- Theorem 3: Exact SU(213) adjoint-to-fundamental quadratic Casimir ratio 2N^2 / (N^2 - 1) > 2 (0 axioms). -/
theorem su213_casimir_ratio_bounds :
    2 * 213 * 213 > 2 * 45368 ∧
    2 * 213 * 213 - 2 * 45368 = 2 := by
  decide

end D4DiscreteDiscrete4DSU213RepresentationDim45368CasimirDynkinBridge
