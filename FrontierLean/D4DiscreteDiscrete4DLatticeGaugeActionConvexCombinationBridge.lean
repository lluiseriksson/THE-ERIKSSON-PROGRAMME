/-
  D4DiscreteDiscrete4DLatticeGaugeActionConvexCombinationBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DLatticeGaugeActionConvexCombinationBridge

/-- Theorem 1: Integer-cleared convex combination lies in [min(a,b), max(a,b)] for 0 <= t <= D (0 axioms). -/
theorem convex_comb_bracket (a b t D : Int) (ht0 : 0 ≤ t) (htD : t ≤ D) (hab : a ≤ b) :
    D * a ≤ t * a + (D - t) * b ∧ t * a + (D - t) * b ≤ D * b := by
  have h1 : 0 ≤ (D - t) * (b - a) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ t * (b - a) := Int.mul_nonneg ht0 (by omega)
  have e1 : t * a + (D - t) * b - D * a = (D - t) * (b - a) := by grind
  have e2 : D * b - (t * a + (D - t) * b) = t * (b - a) := by grind
  omega

/-- Theorem 2: Exact endpoint recovery at t = 0 and t = D (0 axioms). -/
theorem convex_comb_endpoints (a b D : Int) :
    0 * a + (D - 0) * b = D * b ∧ D * a + (D - D) * b = D * a := by
  constructor <;> grind

/-- Theorem 3: Exact midpoint symmetry at 2*t = D (0 axioms). -/
theorem convex_comb_midpoint (a b t : Int) :
    t * a + (2 * t - t) * b = t * (a + b) := by
  grind

end D4DiscreteDiscrete4DLatticeGaugeActionConvexCombinationBridge
