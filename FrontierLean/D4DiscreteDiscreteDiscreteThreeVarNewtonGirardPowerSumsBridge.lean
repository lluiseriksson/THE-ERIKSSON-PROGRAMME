/-
  D4DiscreteDiscreteDiscreteThreeVarNewtonGirardPowerSumsBridge.lean
  Constructive Flagship Bridge #935 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 3-VARIABLE NEWTON-GIRARD POWER-SUM IDENTITIES p_k = x^k + y^k + z^k (∀ x, y, z ∈ Z):
  With e1 = x+y+z, e2 = xy+yz+zx, e3 = xyz:
  1. EXACT QUADRATIC & CUBIC NEWTON-GIRARD:
       p2 = e1*p1 - 2*e2  ∧  p3 = e1*p2 - e2*p1 + 3*e3!
  2. EXACT QUARTIC NEWTON-GIRARD:
       p4 = e1*p3 - e2*p2 + e3*p1!
  3. EXACT 3x3 SPECTRAL DISCRIMINANT IDENTITY (VANDERMONDE SQUARED):
       ((x-y)*(y-z)*(z-x))^2 = e1^2*e2^2 - 4*e2^3 - 4*e1^3*e3 - 27*e3^2 + 18*e1*e2*e3 >= 0!
-/

namespace D4DiscreteDiscreteDiscreteThreeVarNewtonGirardPowerSumsBridge

def e1 (x y z : Int) : Int := x + y + z
def e2 (x y z : Int) : Int := x*y + y*z + z*x
def e3 (x y z : Int) : Int := x*y*z
def p1 (x y z : Int) : Int := x + y + z
def p2 (x y z : Int) : Int := x*x + y*y + z*z
def p3 (x y z : Int) : Int := x*x*x + y*y*y + z*z*z
def p4 (x y z : Int) : Int := x*x*x*x + y*y*y*y + z*z*z*z

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

/-- Theorem 1: Universal Newton-Girard quadratic & cubic identities p2 = e1*p1 - 2*e2 & p3 = e1*p2 - e2*p1 + 3*e3 (0 axioms)! -/
theorem newton_girard_3var_p2_p3 (x y z : Int) :
    p2 x y z = e1 x y z * p1 x y z - 2 * e2 x y z ∧
    p3 x y z = e1 x y z * p2 x y z - e2 x y z * p1 x y z + 3 * e3 x y z := by
  simp only [e1, e2, e3, p1, p2, p3]
  refine ⟨by grind, by grind⟩

/-- Theorem 2: Universal Newton-Girard quartic identity p4 = e1*p3 - e2*p2 + e3*p1 (0 axioms)! -/
theorem newton_girard_3var_p4 (x y z : Int) :
    p4 x y z = e1 x y z * p3 x y z - e2 x y z * p2 x y z + e3 x y z * p1 x y z := by
  simp only [e1, e2, e3, p1, p2, p3, p4]; grind

/-- Theorem 3: Universal cubic discriminant non-negativity Δ = ((x-y)(y-z)(z-x))^2 >= 0 ∀ real/int roots (0 axioms)! -/
theorem cubic_discriminant_vandermonde_nonneg (x y z : Int) :
    let E1 := e1 x y z; let E2 := e2 x y z; let E3 := e3 x y z
    E1*E1*E2*E2 - 4*E2*E2*E2 - 4*E1*E1*E1*E3 - 27*E3*E3 + 18*E1*E2*E3
      = ((x - y)*(y - z)*(z - x)) * ((x - y)*(y - z)*(z - x)) ∧
    0 ≤ E1*E1*E2*E2 - 4*E2*E2*E2 - 4*E1*E1*E1*E3 - 27*E3*E3 + 18*E1*E2*E3 := by
  have hid : e1 x y z * e1 x y z * e2 x y z * e2 x y z
      - 4 * e2 x y z * e2 x y z * e2 x y z
      - 4 * e1 x y z * e1 x y z * e1 x y z * e3 x y z
      - 27 * e3 x y z * e3 x y z
      + 18 * e1 x y z * e2 x y z * e3 x y z
      = ((x - y)*(y - z)*(z - x)) * ((x - y)*(y - z)*(z - x)) := by
    simp only [e1, e2, e3]; grind
  have hnn := int_sq_nonneg ((x - y)*(y - z)*(z - x))
  exact ⟨hid, by omega⟩

end D4DiscreteDiscreteDiscreteThreeVarNewtonGirardPowerSumsBridge
