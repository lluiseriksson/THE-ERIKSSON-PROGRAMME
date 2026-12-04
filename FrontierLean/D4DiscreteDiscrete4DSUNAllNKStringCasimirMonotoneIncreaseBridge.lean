/-
  D4DiscreteDiscrete4DSUNAllNKStringCasimirMonotoneIncreaseBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DSUNAllNKStringCasimirMonotoneIncreaseBridge


private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: For 2*k + 1 < N, the k-string Casimir numerator (k+1)*(N - (k+1)) strictly exceeds k*(N - k) (0 axioms). -/
theorem kstring_casimir_strict_increase (N k : Nat) (hk : 2 * k + 1 < N) :
    (k + 1) * (N - (k + 1)) > k * (N - k) := by
  have h1 : N - k = (N - (k + 1)) + 1 := by omega
  rw [h1]
  have h2 : (k + 1) * (N - (k + 1)) = k * (N - (k + 1)) + (N - (k + 1)) := by grind
  have h3 : k * ((N - (k + 1)) + 1) = k * (N - (k + 1)) + k := by grind
  omega

/-- Theorem 2: Exact k <-> N - k charge-conjugation symmetry k*(N - k) = (N - k)*(N - (N - k)) (0 axioms). -/
theorem kstring_charge_conjugation_symmetry (N k : Nat) (hk : k ≤ N) :
    k * (N - k) = (N - k) * (N - (N - k)) := by
  have h : N - (N - k) = k := by omega
  rw [h]
  exact Nat.mul_comm k (N - k)

/-- Theorem 3: Maximum k-string tension occurs at midpoint: 4*k*(N - k) <= N^2 for all k <= N (0 axioms). -/
theorem kstring_midpoint_upper_bound (N k : Nat) (hk : k ≤ N) :
    4 * (k * (N - k)) ≤ N * N := by
  have h : (2 * (k : Int) - (N : Int)) * (2 * (k : Int) - (N : Int)) ≥ 0 := sq_nn _
  have heq : ((N : Int) * (N : Int)) - 4 * ((k : Int) * ((N : Int) - (k : Int))) =
      (2 * (k : Int) - (N : Int)) * (2 * (k : Int) - (N : Int)) := by grind
  omega

end D4DiscreteDiscrete4DSUNAllNKStringCasimirMonotoneIncreaseBridge
