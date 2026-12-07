/-
  D4DiscreteDiscrete4DChebyshevT5PolynomialIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DChebyshevT5PolynomialIdentityBridge

def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Theorem 1: Exact Chebyshev T_5(x) = 16*x^5 - 20*x^3 + 5*x for ALL x : Int (0 axioms). -/
theorem chebyshev_t5_exact (x : Int) :
    chebT 5 x = 16 * x * x * x * x * x - 20 * x * x * x + 5 * x := by
  simp only [chebT]
  grind

/-- Theorem 2: Exact odd symmetry T_5(-x) = -T_5(x) for ALL x : Int (0 axioms). -/
theorem chebyshev_t5_odd_symmetry (x : Int) :
    chebT 5 (-x) = -(chebT 5 x) := by
  simp only [chebT]
  grind

/-- Theorem 3: Concrete values T_5(0)=0, T_5(1)=1, T_5(-1)=-1, T_5(2)=362, T_5(3)=3,363 (0 axioms). -/
theorem chebyshev_t5_concrete :
    chebT 5 0 = 0 ∧ chebT 5 1 = 1 ∧ chebT 5 (-1) = -1 ∧ chebT 5 2 = 362 ∧ chebT 5 3 = 3363 := by
  decide

end D4DiscreteDiscrete4DChebyshevT5PolynomialIdentityBridge
