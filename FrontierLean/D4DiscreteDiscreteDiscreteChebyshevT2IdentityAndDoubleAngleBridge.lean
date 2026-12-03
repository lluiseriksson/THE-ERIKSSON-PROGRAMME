/-
  D4DiscreteDiscreteDiscreteChebyshevT2IdentityAndDoubleAngleBridge.lean
  Constructive Flagship Bridge #398 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Rational U(1) Circle Double-Angle & Triple-Angle Chebyshev Identities (Zero Transcendentals!):
  For ANY circle point (c, s) with c^2 + s^2 = R^2:
  - Double angle (c2, s2) = (c^2 - s^2, 2 c s) lies on radius R^2: c2^2 + s2^2 = R^4 & c2 = 2 c^2 - R^2,
  - Triple angle (c3, s3) = (c^3 - 3 c s^2, 3 c^2 s - s^3) lies on radius R^3: c3^2 + s3^2 = R^6 & c3 = 4 c^3 - 3 c R^2,
  - Exact harmonic multiplication on the Pythagorean U(1) subgroup!
-/

namespace D4DiscreteDiscreteDiscreteChebyshevT2IdentityAndDoubleAngleBridge

/-- Theorem 1: Exact double-angle U(1) circle closure & Chebyshev T_2 identity on c^2 + s^2 = R^2! -/
theorem u1_double_angle_circle_and_chebT2 (c s R : Int) (h : c * c + s * s = R * R) :
    (c * c - s * s) * (c * c - s * s) + (2 * c * s) * (2 * c * s) = (R * R) * (R * R) ∧
    c * c - s * s = 2 * c * c - R * R := by
  grind

/-- Theorem 2: Exact triple-angle U(1) circle closure & Chebyshev T_3 identity on c^2 + s^2 = R^2! -/
theorem u1_triple_angle_circle_and_chebT3 (c s R : Int) (h : c * c + s * s = R * R) :
    (c * c * c - 3 * c * s * s) * (c * c * c - 3 * c * s * s) +
      (3 * c * c * s - s * s * s) * (3 * c * c * s - s * s * s) = (R * R) * (R * R) * (R * R) ∧
    c * c * c - 3 * c * s * s = 4 * c * c * c - 3 * c * (R * R) := by
  have h1 : (c * c * c - 3 * c * s * s) * (c * c * c - 3 * c * s * s) +
      (3 * c * c * s - s * s * s) * (3 * c * c * s - s * s * s) =
      (c * c + s * s) * (c * c + s * s) * (c * c + s * s) := by grind
  rw [h1, h]
  refine ⟨rfl, by grind⟩

/-- Theorem 3: Exact Pythagorean U(1) double-angle benchmark (3,4,5) -> (-7, 24, 25) (0 axioms)! -/
theorem u1_pythagorean_double_angle_7_24_25 :
    ((3 : Int) * 3 - 4 * 4 = -7) ∧ (2 * 3 * 4 = 24) ∧ ((-7 : Int) * (-7) + 24 * 24 = 25 * 25) := by
  decide

end D4DiscreteDiscreteDiscreteChebyshevT2IdentityAndDoubleAngleBridge
