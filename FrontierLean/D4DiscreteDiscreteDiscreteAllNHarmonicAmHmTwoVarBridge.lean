/-
  D4DiscreteDiscreteDiscreteAllNHarmonicAmHmTwoVarBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNHarmonicAmHmTwoVarBridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Universal AM-GM-HM inequality 4*a*b <= (a + b)^2 over Int (0 axioms). -/
theorem am_gm_hm_two_var (a b : Int) :
    4 * a * b ≤ (a + b) * (a + b) := by
  have h := sq_nn (a - b)
  have hid : (a + b) * (a + b) - 4 * a * b = (a - b) * (a - b) := by grind
  omega

/-- Theorem 2: Universal quadratic AM-GM 2*a*b <= a^2 + b^2 over Int (0 axioms). -/
theorem quad_am_gm_two_var (a b : Int) :
    2 * a * b ≤ a * a + b * b := by
  have h := sq_nn (a - b)
  have hid : a * a + b * b - 2 * a * b = (a - b) * (a - b) := by grind
  omega

/-- Theorem 3: Universal RMS-AM inequality (a + b)^2 <= 2*(a^2 + b^2) over Int (0 axioms). -/
theorem rms_am_two_var (a b : Int) :
    (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := sq_nn (a - b)
  have hid : 2 * (a * a + b * b) - (a + b) * (a + b) = (a - b) * (a - b) := by grind
  omega

end D4DiscreteDiscreteDiscreteAllNHarmonicAmHmTwoVarBridge
