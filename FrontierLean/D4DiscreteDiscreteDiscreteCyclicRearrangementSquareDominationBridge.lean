/-
  D4DiscreteDiscreteDiscreteCyclicRearrangementSquareDominationBridge.lean
  Constructive Flagship Bridge #617 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal Cyclic-Plaquette Rearrangement & Square-Domination Inequalities (3-Link & 4-Link Loops):
  - Universal 3-link (D_4 triangle) bound:  a b + b c + c a ≤ a^2 + b^2 + c^2  ∀ a, b, c ∈ Z,
    with exact SOS gap 2(a^2+b^2+c^2 - ab - bc - ca) = (a-b)^2 + (b-c)^2 + (c-a)^2 ≥ 0!
  - Universal 4-link (Z^4 square) bound:    a b + b c + c d + d a ≤ a^2 + b^2 + c^2 + d^2  ∀ a, b, c, d ∈ Z,
    with exact SOS gap 2(Σ x_i^2 - Σ x_i x_{i+1}) = (a-b)^2 + (b-c)^2 + (c-d)^2 + (d-a)^2 ≥ 0!
  - Universal 4-variable quartic-to-pair bound: a^4 + b^4 + c^4 + d^4 ≥ 4 a b c d  ∀ a, b, c, d ∈ Z!
-/

namespace D4DiscreteDiscreteDiscreteCyclicRearrangementSquareDominationBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn := Int.mul_nonneg (by omega : 0 ≤ -x) (by omega : 0 ≤ -x); grind

/-- Theorem 1: Universal 3-link triangle cyclic bound ab + bc + ca ≤ a^2 + b^2 + c^2 ∀ a, b, c ∈ Z! -/
theorem cyclic_3link_square_domination (a b c : Int) :
    a * b + b * c + c * a ≤ a * a + b * b + c * c := by
  have hid : 2 * (a * a + b * b + c * c - (a * b + b * c + c * a)) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a) := by grind
  have s1 := sq_nonneg (a - b); have s2 := sq_nonneg (b - c); have s3 := sq_nonneg (c - a)
  omega

/-- Theorem 2: Universal 4-link square cyclic bound ab + bc + cd + da ≤ a^2 + b^2 + c^2 + d^2 ∀ a, b, c, d ∈ Z! -/
theorem cyclic_4link_square_domination (a b c d : Int) :
    a * b + b * c + c * d + d * a ≤ a * a + b * b + c * c + d * d := by
  have hid : 2 * (a * a + b * b + c * c + d * d - (a * b + b * c + c * d + d * a)) =
      (a - b) * (a - b) + (b - c) * (b - c) + (c - d) * (c - d) + (d - a) * (d - a) := by grind
  have s1 := sq_nonneg (a - b); have s2 := sq_nonneg (b - c)
  have s3 := sq_nonneg (c - d); have s4 := sq_nonneg (d - a)
  omega

/-- Theorem 3: Universal 4-variable quartic AM-GM 4 a b c d ≤ a^4 + b^4 + c^4 + d^4 ∀ a, b, c, d ∈ Z! -/
theorem four_var_quartic_am_gm_exact (a b c d : Int) :
    4 * a * b * c * d ≤ a * a * a * a + b * b * b * b + c * c * c * c + d * d * d * d := by
  have hid : a * a * a * a + b * b * b * b + c * c * c * c + d * d * d * d - 4 * a * b * c * d =
      (a * a - b * b) * (a * a - b * b) + (c * c - d * d) * (c * c - d * d) +
      2 * ((a * b - c * d) * (a * b - c * d)) := by grind
  have s1 := sq_nonneg (a * a - b * b)
  have s2 := sq_nonneg (c * c - d * d)
  have s3 := sq_nonneg (a * b - c * d)
  omega

end D4DiscreteDiscreteDiscreteCyclicRearrangementSquareDominationBridge
