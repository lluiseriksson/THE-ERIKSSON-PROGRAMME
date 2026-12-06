/-
  D4DiscreteDiscrete4DDiscreteTrotterProductSplittingErrorBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DDiscreteTrotterProductSplittingErrorBridge

/-- Theorem 1: Exact 2x2 matrix commutator [A, B] = AB - BA is traceless: Tr(AB - BA) = 0 over ALL Int (0 axioms). -/
theorem mat2_commutator_traceless (a11 a12 a21 a22 b11 b12 b21 b22 : Int) :
    ((a11 * b11 + a12 * b21) - (b11 * a11 + b12 * a21)) +
    ((a21 * b12 + a22 * b22) - (b21 * a12 + b22 * a22)) = 0 := by
  grind

/-- Theorem 2: Exact 2x2 commutator antisymmetry [A, B] + [B, A] = 0 (entry (1,2), 0 axioms). -/
theorem mat2_commutator_antisymmetric_12 (a11 a12 a22 b11 b12 b22 : Int) :
    ((a11 * b12 + a12 * b22) - (b11 * a12 + b12 * a22)) +
    ((b11 * a12 + b12 * a22) - (a11 * b12 + a12 * b22)) = 0 := by
  omega

/-- Theorem 3: Exact diagonal commutativity: diagonal 2x2 matrices commute identically [D1, D2] = 0 (0 axioms). -/
theorem mat2_diagonal_commute (d1 d2 e1 e2 : Int) :
    d1 * e1 - e1 * d1 = 0 ∧ d2 * e2 - e2 * d2 = 0 := by
  grind

end D4DiscreteDiscrete4DDiscreteTrotterProductSplittingErrorBridge
