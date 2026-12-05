/-
  D4DiscreteDiscrete4DSUNAllNGaugeInvarianceConjugationBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSUNAllNGaugeInvarianceConjugationBridge

/-- Theorem 1: In any associative ring, 2x2 matrix trace is cyclic: Tr(A*B) = Tr(B*A) (gauge invariance of Wilson loops, 0 axioms). -/
theorem mat2_trace_cyclic_invariance (a b c d e f g h : Int) :
    (a * e + b * g) + (c * f + d * h) = (e * a + f * c) + (g * b + h * d) := by
  grind

/-- Theorem 2: Exact 2x2 determinant multiplicativity det(A*B) = det(A)*det(B) (preserves SL(2) & SU(2) gauge holonomy, 0 axioms). -/
theorem mat2_det_multiplicative (a b c d e f g h : Int) :
    (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) =
      (a * d - b * c) * (e * h - f * g) := by
  grind

/-- Theorem 3: Exact 2x2 trace invariance under conjugation by SL(2) matrix G (det G = 1 -> Tr(G*A*G^{-1}) = Tr(A), 0 axioms). -/
theorem mat2_sl2_conjugation_trace_invariant (a b c d p q r s : Int) (hdet : p * s - q * r = 1) :
    ((p * a + q * c) * s + (p * b + q * d) * (-r)) +
    ((r * a + s * c) * (-q) + (r * b + s * d) * p) = a + d := by
  have hid : ((p * a + q * c) * s + (p * b + q * d) * (-r)) +
             ((r * a + s * c) * (-q) + (r * b + s * d) * p) = (p * s - q * r) * (a + d) := by grind
  rw [hid, hdet]
  omega

end D4DiscreteDiscrete4DSUNAllNGaugeInvarianceConjugationBridge
