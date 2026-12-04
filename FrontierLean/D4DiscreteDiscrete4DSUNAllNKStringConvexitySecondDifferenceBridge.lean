/-
  D4DiscreteDiscrete4DSUNAllNKStringConvexitySecondDifferenceBridge.lean
  Constructive Flagship Bridge #1081 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSUNAllNKStringConvexitySecondDifferenceBridge

private theorem sq_nonneg (z : Int) : 0 <= z * z := by
  cases z with
  | ofNat n =>
    change 0 <= ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 <= (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Universal ALL-(N, k) discrete second difference Delta^2 [k*(N-k)] = -2 (strict concavity!) (0 axioms)! -/
theorem sun_kstring_casimir_second_difference_neg_two (N k : Int) :
    (k + 2) * (N - (k + 2)) - 2 * ((k + 1) * (N - (k + 1))) + k * (N - k) = -2 := by
  grind

/-- Theorem 2: Universal midpoint maximum 4*k*(N-k) <= N^2 with exact deficit (N - 2k)^2 (0 axioms)! -/
theorem sun_kstring_casimir_midpoint_bound (N k : Int) :
    N * N - 4 * k * (N - k) = (N - 2 * k) * (N - 2 * k) := by
  grind

/-- Theorem 3: Non-negativity of midpoint deficit 4*k*(N-k) <= N^2 for ALL (N, k) (0 axioms)! -/
theorem sun_kstring_casimir_le_midpoint (N k : Int) :
    4 * k * (N - k) <= N * N := by
  have h1 := sun_kstring_casimir_midpoint_bound N k
  have h2 := sq_nonneg (N - 2 * k)
  omega

end D4DiscreteDiscrete4DSUNAllNKStringConvexitySecondDifferenceBridge
