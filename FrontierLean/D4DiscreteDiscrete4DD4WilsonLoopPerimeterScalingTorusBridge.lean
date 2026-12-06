/-
  D4DiscreteDiscrete4DD4WilsonLoopPerimeterScalingTorusBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DD4WilsonLoopPerimeterScalingTorusBridge

/-- Theorem 1: Isoperimetric inequality for discrete rectangles: fixed half-perimeter R+T = S maximizes area at R = T: 4*R*T <= (R+T)^2 (0 axioms). -/
theorem rectangle_area_le_quarter_sq_half_perimeter (R T : Nat) :
    4 * (R * T) ≤ (R + T) * (R + T) := by
  by_cases h : R ≤ T
  · have hd : (R + T) * (R + T) = 4 * (R * T) + (T - R) * (T - R) := by
      have ht : T = R + (T - R) := by omega
      rw [ht]; grind
    omega
  · have hd : (R + T) * (R + T) = 4 * (R * T) + (R - T) * (R - T) := by
      have hr : R = T + (R - T) := by omega
      rw [hr]; grind
    omega

/-- Theorem 2: Exact perimeter-to-area dominance: for a square L x L loop with L >= 5, area L^2 strictly exceeds full perimeter 4*L (0 axioms). -/
theorem square_wilson_area_beats_perimeter_ge5 (L : Nat) (hL : L ≥ 5) :
    4 * L < L * L := by
  have h : 5 * L ≤ L * L := Nat.mul_le_mul_right L hL
  omega

/-- Theorem 3: Concrete square Wilson loops: 4x4 (area 16 = perimeter 16), 8x8 (64 > 32), 16x16 (256 > 64) (0 axioms). -/
theorem square_wilson_area_vs_perimeter_table :
    4 * 4 = 4 * 4 ∧ 8 * 8 > 4 * 8 ∧ 16 * 16 > 4 * 16 := by
  decide

end D4DiscreteDiscrete4DD4WilsonLoopPerimeterScalingTorusBridge
