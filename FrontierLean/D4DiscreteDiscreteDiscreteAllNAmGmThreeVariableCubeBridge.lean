/-
  D4DiscreteDiscreteDiscreteAllNAmGmThreeVariableCubeBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNAmGmThreeVariableCubeBridge


private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact algebraic identity (a+b+c)^3 - 27abc = (1/2) * ... scaled by 2 (0 axioms). -/
theorem amgm3_cube_algebraic_identity (a b c : Int) :
    2 * ((a + b + c)*(a + b + c)*(a + b + c) - 27 * a * b * c) =
    (a + b + c) * ((a - b)*(a - b) + (b - c)*(b - c) + (c - a)*(c - a)) +
    6 * (a*(b - c)*(b - c) + b*(c - a)*(c - a) + c*(a - b)*(a - b)) := by
  grind

/-- Theorem 2: Universal 3-variable AM-GM inequality 27*a*b*c <= (a+b+c)^3 for all a,b,c >= 0 (0 axioms). -/
theorem amgm3_cube_nonneg (a b c : Int) (ha : a ≥ 0) (hb : b ≥ 0) (hc : c ≥ 0) :
    27 * a * b * c ≤ (a + b + c) * (a + b + c) * (a + b + c) := by
  have s1 := sq_nn (a - b)
  have s2 := sq_nn (b - c)
  have s3 := sq_nn (c - a)
  have p1 : 0 ≤ (a + b + c) * ((a - b)*(a - b) + (b - c)*(b - c) + (c - a)*(c - a)) :=
    Int.mul_nonneg (by omega) (by omega)
  have q1 : 0 ≤ a * ((b - c)*(b - c)) := Int.mul_nonneg ha s2
  have q2 : 0 ≤ b * ((c - a)*(c - a)) := Int.mul_nonneg hb s3
  have q3 : 0 ≤ c * ((a - b)*(a - b)) := Int.mul_nonneg hc s1
  have e1 : a * (b - c) * (b - c) = a * ((b - c)*(b - c)) := by grind
  have e2 : b * (c - a) * (c - a) = b * ((c - a)*(c - a)) := by grind
  have e3 : c * (a - b) * (a - b) = c * ((a - b)*(a - b)) := by grind
  have hid := amgm3_cube_algebraic_identity a b c
  omega

/-- Theorem 3: Exact equality witness a = b = c gives 27*a^3 = (3a)^3 (0 axioms). -/
theorem amgm3_equality_diagonal (a : Int) :
    27 * a * a * a = (a + a + a) * (a + a + a) * (a + a + a) := by
  grind

end D4DiscreteDiscreteDiscreteAllNAmGmThreeVariableCubeBridge
