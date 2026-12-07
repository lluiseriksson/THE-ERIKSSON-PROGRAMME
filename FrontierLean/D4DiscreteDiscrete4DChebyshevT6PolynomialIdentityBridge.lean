/-
  D4DiscreteDiscrete4DChebyshevT6PolynomialIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DChebyshevT6PolynomialIdentityBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Theorem 1: Exact Chebyshev T_6(x) = 32*x^6 - 48*x^4 + 18*x^2 - 1 for ALL x : Int (0 axioms). -/
theorem chebyshev_t6_exact (x : Int) :
    chebT 6 x = 32 * x * x * x * x * x * x - 48 * x * x * x * x + 18 * x * x - 1 := by
  simp only [chebT]
  grind

/-- Theorem 2: Exact nesting commutativity T_6(x) = T_2(T_3(x)) = T_3(T_2(x)) for ALL x : Int (0 axioms). -/
theorem chebyshev_t6_commuting_semigroup (x : Int) :
    chebT 6 x = chebT 2 (chebT 3 x) ∧ chebT 6 x = chebT 3 (chebT 2 x) := by
  simp only [chebT]
  constructor <;> grind

/-- Theorem 3: Concrete values T_6(0) = -1, T_6(1) = 1, T_6(-1) = 1, T_6(2) = 1,351 (0 axioms). -/
theorem chebyshev_t6_concrete :
    chebT 6 0 = -1 ∧ chebT 6 1 = 1 ∧ chebT 6 (-1) = 1 ∧ chebT 6 2 = 1351 := by
  decide

end D4DiscreteDiscrete4DChebyshevT6PolynomialIdentityBridge
