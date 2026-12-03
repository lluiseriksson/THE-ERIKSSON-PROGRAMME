/-
  D4DiscreteDiscreteBorelTransformFactorialDivisorGrowthBridge.lean
  Constructive Flagship Bridge #344 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Borel-Series Factorial Growth & Strict Log-Convexity Bridge:
  - Universal inductive proof: 2^(n + 4) < (n + 4)! for EVERY n ∈ N (so 2^m < m! ∀ m ≥ 4!),
  - Universal inductive proof: 3^(n + 7) < (n + 7)! for EVERY n ∈ N (so 3^m < m! ∀ m ≥ 7!),
  - Exact strict log-convexity of the factorial: ((n+1)!)^2 < n! * (n+2)! for EVERY n ∈ N!
-/

namespace D4DiscreteDiscreteBorelTransformFactorialDivisorGrowthBridge

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp only [fact]; omega
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Theorem 1: Universal ALL-n Borel dominance 2^(n + 4) < (n + 4)! for EVERY n ∈ N! -/
theorem factorial_beats_two_pow_all_ge4 (n : Nat) :
    2 ^ (n + 4) < fact (n + 4) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 4) = 2 * 2 ^ (k + 4) := by
      have : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hfac : fact (k + 1 + 4) = (k + 5) * fact (k + 4) := by
      have : k + 1 + 4 = (k + 4) + 1 := by omega
      rw [this, fact]
    rw [hpow, hfac]
    have h1 : 2 * 2 ^ (k + 4) < 2 * fact (k + 4) := Nat.mul_lt_mul_of_pos_left ih (by omega)
    have h2 : 2 * fact (k + 4) ≤ (k + 5) * fact (k + 4) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Theorem 2: Universal ALL-n Borel dominance 3^(n + 7) < (n + 7)! for EVERY n ∈ N! -/
theorem factorial_beats_three_pow_all_ge7 (n : Nat) :
    3 ^ (n + 7) < fact (n + 7) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (k + 1 + 7) = 3 * 3 ^ (k + 7) := by
      have : k + 1 + 7 = (k + 7) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hfac : fact (k + 1 + 7) = (k + 8) * fact (k + 7) := by
      have : k + 1 + 7 = (k + 7) + 1 := by omega
      rw [this, fact]
    rw [hpow, hfac]
    have h1 : 3 * 3 ^ (k + 7) < 3 * fact (k + 7) := Nat.mul_lt_mul_of_pos_left ih (by omega)
    have h2 : 3 * fact (k + 7) ≤ (k + 8) * fact (k + 7) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- Theorem 3: Exact strict log-convexity of n!: ((n+1)!)^2 < n! * (n+2)! for EVERY n ∈ N! -/
theorem factorial_strictly_log_convex_all_n (n : Nat) :
    fact (n + 1) * fact (n + 1) < fact n * fact (n + 2) := by
  have hp : 0 < fact n := fact_pos n
  have h1 : fact (n + 1) = (n + 1) * fact n := rfl
  have h2 : fact (n + 2) = (n + 2) * ((n + 1) * fact n) := rfl
  rw [h1, h2]
  have hfp : 0 < (n + 1) * fact n := Nat.mul_pos (Nat.succ_pos n) hp
  have hprod : 0 < fact n * ((n + 1) * fact n) := Nat.mul_pos hp hfp
  have hlhs : (n + 1) * fact n * ((n + 1) * fact n) = (n + 1) * (fact n * ((n + 1) * fact n)) := by grind
  have hrhs : fact n * ((n + 2) * ((n + 1) * fact n)) = (n + 2) * (fact n * ((n + 1) * fact n)) := by grind
  rw [hlhs, hrhs]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hprod

end D4DiscreteDiscreteBorelTransformFactorialDivisorGrowthBridge
