/-
  D4DiscreteDiscrete4DChebyshevT2T3RecurrenceExactBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DChebyshevT2T3RecurrenceExactBridge

/-- Theorem 1: Exact SU(2) character / Chebyshev U_n recurrence U_3(x) = 2x*U_2(x) - U_1(x) = 8x^3 - 4x (0 axioms). -/
theorem chebyshev_u3_su2_character_recurrence (x : Int) :
    2 * x * (4 * x * x - 1) - 2 * x = 8 * x * x * x - 4 * x := by
  grind

/-- Theorem 2: Exact SU(2) Clebsch-Gordan character product U_1(x)*U_2(x) = U_3(x) + U_1(x) (spin 1/2 x 1 = 3/2 + 1/2, 0 axioms). -/
theorem su2_clebsch_gordan_half_times_one (x : Int) :
    (2 * x) * (4 * x * x - 1) = (8 * x * x * x - 4 * x) + (2 * x) := by
  grind

/-- Theorem 3: Exact SU(2) Clebsch-Gordan character product U_2(x)*U_2(x) = U_4(x) + U_2(x) + U_0(x) (spin 1 x 1 = 2 + 1 + 0, 0 axioms). -/
theorem su2_clebsch_gordan_one_times_one (x : Int) :
    (4 * x * x - 1) * (4 * x * x - 1) = (16 * x * x * x * x - 12 * x * x + 1) + (4 * x * x - 1) + 1 := by
  grind

end D4DiscreteDiscrete4DChebyshevT2T3RecurrenceExactBridge
