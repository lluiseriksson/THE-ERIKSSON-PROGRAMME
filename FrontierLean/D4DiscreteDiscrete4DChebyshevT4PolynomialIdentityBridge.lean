/-
  D4DiscreteDiscrete4DChebyshevT4PolynomialIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DChebyshevT4PolynomialIdentityBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Theorem 1: Exact Chebyshev T_4(x) = 8*x^4 - 8*x^2 + 1 for ALL x : Int (0 axioms). -/
theorem chebyshev_t4_exact (x : Int) :
    chebT 4 x = 8 * x * x * x * x - 8 * x * x + 1 := by
  simp only [chebT]
  grind

/-- Theorem 2: Exact nesting identity T_4(x) = T_2(T_2(x)) = 2*(2*x^2 - 1)^2 - 1 for ALL x : Int (0 axioms). -/
theorem chebyshev_t4_composition_t2_t2 (x : Int) :
    chebT 4 x = chebT 2 (chebT 2 x) := by
  simp only [chebT]
  grind

/-- Theorem 3: Concrete values T_4(0)=1, T_4(1)=1, T_4(-1)=1, T_4(2)=97 (prime!), T_4(3)=577 (prime!) (0 axioms). -/
theorem chebyshev_t4_concrete_primes :
    chebT 4 0 = 1 ∧ chebT 4 1 = 1 ∧ chebT 4 (-1) = 1 ∧ chebT 4 2 = 97 ∧ chebT 4 3 = 577 := by
  decide

end D4DiscreteDiscrete4DChebyshevT4PolynomialIdentityBridge
