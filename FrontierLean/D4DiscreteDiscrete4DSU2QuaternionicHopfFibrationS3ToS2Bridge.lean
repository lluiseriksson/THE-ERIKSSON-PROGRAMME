/-
  D4DiscreteDiscrete4DSU2QuaternionicHopfFibrationS3ToS2Bridge.lean
  Constructive Flagship Bridge #401 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Quaternionic Hopf Fibration π : S^3 -> S^2 (SU(2) -> SU(2)/U(1) ≅ S^2, Dirac Monopole Bundle!):
    π(a, b, c, d) = (2(a c + b d),  2(b c - a d),  a^2 + b^2 - c^2 - d^2)
  - Exact spherical norm-squaring law: ‖π(a, b, c, d)‖_3^2 = (a^2 + b^2 + c^2 + d^2)^2 ∀ a, b, c, d ∈ Z,
  - Exact U(1) fiber gauge invariance: acting on (a + i b, c + i d) by phase (u + i v) scales π by u^2 + v^2,
  - Exact Z_2 center antipodal invariance: π(-a, -b, -c, -d) = π(a, b, c, d)!
-/

namespace D4DiscreteDiscrete4DSU2QuaternionicHopfFibrationS3ToS2Bridge

def hopfX (a b c d : Int) : Int := 2 * (a * c + b * d)
def hopfY (a b c d : Int) : Int := 2 * (b * c - a * d)
def hopfZ (a b c d : Int) : Int := a * a + b * b - c * c - d * d

/-- Theorem 1: EXACT Hopf Fibration S^3 -> S^2 norm identity
    ‖π(a, b, c, d)‖_3^2 = (a^2 + b^2 + c^2 + d^2)^2 for EVERY (a, b, c, d) ∈ Z^4! -/
theorem hopf_fibration_s3_to_s2_exact (a b c d : Int) :
    hopfX a b c d * hopfX a b c d + hopfY a b c d * hopfY a b c d + hopfZ a b c d * hopfZ a b c d =
    (a * a + b * b + c * c + d * d) * (a * a + b * b + c * c + d * d) := by
  simp only [hopfX, hopfY, hopfZ]; grind

/-- Theorem 2: Exact U(1) fiber invariance: multiplying both complex components (a+ib, c+id) by (u+iv)
    scales the Hopf S^2 projection uniformly by (u^2 + v^2) (invariant on S^2 for all unit U(1) phases)! -/
theorem hopf_fibration_u1_fiber_invariant (a b c d u v : Int) :
    let a' := u * a - v * b
    let b' := u * b + v * a
    let c' := u * c - v * d
    let d' := u * d + v * c
    let r2 := u * u + v * v
    hopfX a' b' c' d' = r2 * hopfX a b c d ∧
    hopfY a' b' c' d' = r2 * hopfY a b c d ∧
    hopfZ a' b' c' d' = r2 * hopfZ a b c d := by
  simp only [hopfX, hopfY, hopfZ]; grind

/-- Theorem 3: Exact Z_2 center antipodal invariance π(-a, -b, -c, -d) = π(a, b, c, d)! -/
theorem hopf_fibration_z2_antipodal_invariant (a b c d : Int) :
    hopfX (-a) (-b) (-c) (-d) = hopfX a b c d ∧
    hopfY (-a) (-b) (-c) (-d) = hopfY a b c d ∧
    hopfZ (-a) (-b) (-c) (-d) = hopfZ a b c d := by
  simp only [hopfX, hopfY, hopfZ]; grind

end D4DiscreteDiscrete4DSU2QuaternionicHopfFibrationS3ToS2Bridge
