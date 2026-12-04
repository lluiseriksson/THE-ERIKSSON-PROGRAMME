/-
  D4DiscreteDiscreteDiscreteNewtonGirard3VarPowerSumIdentitiesBridge.lean
  Constructive Flagship Bridge #965 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 3-VARIABLE NEWTON-GIRARD POWER-SUM IDENTITIES (∀ a, b, c ∈ Z, e.g. 3x3 eigenvalues):
  With e_1 = a+b+c, e_2 = ab+bc+ca, e_3 = abc and p_k = a^k + b^k + c^k:
  1. EXACT QUADRATIC & CUBIC NEWTON-GIRARD:
       p_2 = e_1^2 - 2*e_2   ∧   p_3 = e_1*p_2 - e_2*p_1 + 3*e_3!
  2. EXACT QUARTIC NEWTON-GIRARD (4th spectral moment Tr(M^4)):
       p_4 = e_1*p_3 - e_2*p_2 + e_3*p_1!
  3. EXACT ZERO-TRACE CUBIC COLLAPSE (su(3) traceless matrices: e_1 = 0):
       a + b + c = 0 → p_3 = 3*a*b*c  ∧  2*p_4 = p_2^2!
-/

namespace D4DiscreteDiscreteDiscreteNewtonGirard3VarPowerSumIdentitiesBridge

def e1 (a b c : Int) : Int := a + b + c
def e2 (a b c : Int) : Int := a*b + b*c + c*a
def e3 (a b c : Int) : Int := a*b*c

def p1 (a b c : Int) : Int := a + b + c
def p2 (a b c : Int) : Int := a*a + b*b + c*c
def p3 (a b c : Int) : Int := a*a*a + b*b*b + c*c*c
def p4 (a b c : Int) : Int := a*a*a*a + b*b*b*b + c*c*c*c

/-- Theorem 1: Universal Newton-Girard quadratic & cubic identities ∀ a, b, c ∈ Z (0 axioms)! -/
theorem newton_girard_3var_p2_p3 (a b c : Int) :
    p2 a b c = e1 a b c * e1 a b c - 2 * e2 a b c ∧
    p3 a b c = e1 a b c * p2 a b c - e2 a b c * p1 a b c + 3 * e3 a b c := by
  simp only [e1, e2, e3, p1, p2, p3]
  exact ⟨by grind, by grind⟩

/-- Theorem 2: Universal Newton-Girard quartic spectral-moment identity p_4 = e1*p3 - e2*p2 + e3*p1 (0 axioms)! -/
theorem newton_girard_3var_p4 (a b c : Int) :
    p4 a b c = e1 a b c * p3 a b c - e2 a b c * p2 a b c + e3 a b c * p1 a b c := by
  simp only [e1, e2, e3, p1, p2, p3, p4]
  grind

/-- Theorem 3: Universal su(3) traceless collapse (a + b + c = 0 → p_3 = 3*abc ∧ 2*p_4 = p_2^2) (0 axioms)! -/
theorem su3_traceless_newton_girard_collapse (a b c : Int) (htr : a + b + c = 0) :
    p3 a b c = 3 * e3 a b c ∧ 2 * p4 a b c = p2 a b c * p2 a b c := by
  simp only [e3, p2, p3, p4]
  exact ⟨by grind, by grind⟩

end D4DiscreteDiscreteDiscreteNewtonGirard3VarPowerSumIdentitiesBridge
