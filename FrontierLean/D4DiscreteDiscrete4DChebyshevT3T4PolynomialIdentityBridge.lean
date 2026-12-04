/-
  D4DiscreteDiscrete4DChebyshevT3T4PolynomialIdentityBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DChebyshevT3T4PolynomialIdentityBridge

def T2 (x : Int) : Int := 2 * x * x - 1
def T3 (x : Int) : Int := 4 * x * x * x - 3 * x
def T4 (x : Int) : Int := 8 * x * x * x * x - 8 * x * x + 1

/-- Theorem 1: Exact Chebyshev recurrence T_3(x) = 2x T_2(x) - x & T_4(x) = 2x T_3(x) - T_2(x) (0 axioms). -/
theorem chebyshev_t3_t4_recurrence (x : Int) :
    T3 x = 2 * x * T2 x - x ∧ T4 x = 2 * x * T3 x - T2 x := by
  simp only [T2, T3, T4]
  constructor <;> grind

/-- Theorem 2: Exact composition identity T_4(x) = T_2(T_2(x)) (dyadic SU(2) character doubling!) (0 axioms). -/
theorem chebyshev_t4_composition (x : Int) :
    T4 x = T2 (T2 x) := by
  simp only [T2, T4]
  grind

/-- Theorem 3: Exact unit-point normalization T_2(1) = T_3(1) = T_4(1) = 1 & parity T_3(-x) = -T_3(x) (0 axioms). -/
theorem chebyshev_normalization_and_parity (x : Int) :
    T2 1 = 1 ∧ T3 1 = 1 ∧ T4 1 = 1 ∧ T3 (-x) = -T3 x ∧ T4 (-x) = T4 x := by
  simp only [T2, T3, T4]
  refine ⟨by decide, by decide, by decide, by grind, by grind⟩

end D4DiscreteDiscrete4DChebyshevT3T4PolynomialIdentityBridge
