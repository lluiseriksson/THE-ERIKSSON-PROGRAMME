/-
  D4DiscreteDiscrete4DSU3CubicCasimirAndConjugateDimBridge.lean
  Constructive Flagship Bridge #363 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact SU(3) Pure-Gluon (Zero-Triality Self-Conjugate) Representation Sector (p, p):
  - Exact Weyl dimension formula for self-conjugate irreps (p, p) (1, 8, 27, 64, 125, ...):
    d(p, p) = (p + 1)(p + 1)(2p + 2) / 2 = (p + 1)^3 for EVERY p ∈ N!
  - Exact quadratic Casimir for self-conjugate irreps (p, p) (0, 3, 8, 15, 24, ...):
    3 * C_2(p, p) = p^2 + p^2 + p^2 + 3p + 3p = 3 * p (p + 2) ⟹ C_2(p, p) = p (p + 2) ∈ N!
  - Exact charge-conjugation dimension & Casimir symmetry d(p, q) = d(q, p), C_2(p, q) = C_2(q, p)!
-/

namespace D4DiscreteDiscrete4DSU3CubicCasimirAndConjugateDimBridge

def twiceDimSU3 (p q : Nat) : Nat := (p + 1) * (q + 1) * (p + q + 2)
def threeCasSU3 (p q : Nat) : Nat := p * p + p * q + q * q + 3 * p + 3 * q

/-- Theorem 1: Exact cubic dimension law for ALL pure-gluon self-conjugate SU(3) irreps (p, p):
    2 * d(p, p) = 2 * (p + 1)^3 for EVERY p ∈ N (1, 8, 27, 64, 125, ...)! -/
theorem su3_self_conjugate_pure_gluon_cubic_dimension (p : Nat) :
    twiceDimSU3 p p = 2 * ((p + 1) * (p + 1) * (p + 1)) := by
  simp only [twiceDimSU3]
  grind

/-- Theorem 2: Exact integer quadratic Casimir law for ALL pure-gluon self-conjugate SU(3) irreps:
    3 * C_2(p, p) = 3 * (p * (p + 2)) (so C_2(1,1) = 3 [adjoint 8], C_2(2,2) = 8 [27], ...) ∀ p ∈ N! -/
theorem su3_self_conjugate_integer_casimir (p : Nat) :
    threeCasSU3 p p = 3 * (p * (p + 2)) := by
  simp only [threeCasSU3]
  grind

/-- Theorem 3: Exact charge-conjugation symmetry d(p, q) = d(q, p) and C_2(p, q) = C_2(q, p) ∀ p, q ∈ N! -/
theorem su3_charge_conjugation_invariance (p q : Nat) :
    twiceDimSU3 p q = twiceDimSU3 q p ∧ threeCasSU3 p q = threeCasSU3 q p := by
  simp only [twiceDimSU3, threeCasSU3]
  grind

end D4DiscreteDiscrete4DSU3CubicCasimirAndConjugateDimBridge
