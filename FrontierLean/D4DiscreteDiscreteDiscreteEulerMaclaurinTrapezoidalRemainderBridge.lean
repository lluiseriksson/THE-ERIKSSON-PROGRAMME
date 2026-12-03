/-
  D4DiscreteDiscreteDiscreteEulerMaclaurinTrapezoidalRemainderBridge.lean
  Constructive Flagship Bridge #376 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Quadrature Error Anatomy on Arbitrary Quadratics f(x) = a x^2 + b x + c on [u, v]:
  With exact integral 6 I = (v - u) (2 a (u^2 + u v + v^2) + 3 b (u + v) + 6 c):
  - Exact trapezoidal overestimate: 6 T - 6 I = a (v - u)^3 ≥ 0 (when a ≥ 0, v ≥ u),
  - Exact midpoint underestimate:   6 I - 6 M = (a/2) (v - u)^3 (cleared: 12 I - 12 M = a (v - u)^3),
  - Exact 2:1 Simpson cancellation: 2 M + T = 3 I identically for EVERY quadratic (a, b, c) and [u, v]!
-/

namespace D4DiscreteDiscreteDiscreteEulerMaclaurinTrapezoidalRemainderBridge

def qf (a b c x : Int) : Int := a * x * x + b * x + c
def int12 (a b c u v : Int) : Int :=
  (v - u) * (4 * a * (u * u + u * v + v * v) + 6 * b * (u + v) + 12 * c)
def trap12 (a b c u v : Int) : Int :=
  6 * (v - u) * (qf a b c u + qf a b c v)
def mid12 (a b c u v : Int) : Int :=
  3 * (v - u) * (a * (u + v) * (u + v) + 2 * b * (u + v) + 4 * c)

/-- Theorem 1: Exact Euler-Maclaurin trapezoidal error 12 T - 12 I = 2 a (v - u)^3 ∀ a, b, c, u, v ∈ Z! -/
theorem trapezoidal_quadratic_error_exact (a b c u v : Int) :
    trap12 a b c u v - int12 a b c u v = 2 * a * ((v - u) * (v - u) * (v - u)) := by
  simp only [trap12, int12, qf]; grind

/-- Theorem 2: Exact midpoint error 12 I - 12 M = a (v - u)^3 ∀ a, b, c, u, v ∈ Z! -/
theorem midpoint_quadratic_error_exact (a b c u v : Int) :
    int12 a b c u v - mid12 a b c u v = a * ((v - u) * (v - u) * (v - u)) := by
  simp only [mid12, int12]; grind

/-- Theorem 3: Exact Simpson's 2:1 cancellation 2 M + T = 3 I for EVERY quadratic & interval [u, v]! -/
theorem simpson_two_to_one_exact_cancellation (a b c u v : Int) :
    2 * mid12 a b c u v + trap12 a b c u v = 3 * int12 a b c u v := by
  have ht := trapezoidal_quadratic_error_exact a b c u v
  have hm := midpoint_quadratic_error_exact a b c u v
  grind

end D4DiscreteDiscreteDiscreteEulerMaclaurinTrapezoidalRemainderBridge
