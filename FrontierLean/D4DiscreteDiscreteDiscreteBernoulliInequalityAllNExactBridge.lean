/-
  D4DiscreteDiscreteDiscreteBernoulliInequalityAllNExactBridge.lean
  Constructive Flagship Bridge #548 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Constructive Bernoulli Inequality (Foundational RG Small-Field Exponential Bound):
  For ANY integer h ≥ -1 and ANY exponent n ∈ N:
  - Exact Bernoulli lower bound: 1 + n * h ≤ (1 + h)^n  ∀ h ≥ -1, ∀ n ∈ N!
  - Exact quadratic strengthening for h ≥ 0:
      2 * (1 + h)^n ≥ 2 + 2 * n * h + n * (n - 1) * h^2  ∀ h ≥ 0, ∀ n ∈ N!
  - Exact non-negativity of (1 + h)^n for all h ≥ -1 and n ∈ N!
-/

namespace D4DiscreteDiscreteDiscreteBernoulliInequalityAllNExactBridge

def intPow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * intPow x n

/-- Theorem 1: Universal non-negativity 0 ≤ (1 + h)^n ∀ h ≥ -1, ∀ n ∈ N! -/
theorem one_plus_h_pow_nonneg_all_n (h : Int) (hh : -1 ≤ h) (n : Nat) :
    0 ≤ intPow (1 + h) n := by
  induction n with
  | zero => simp only [intPow]; omega
  | succ m ih =>
    simp only [intPow]
    exact Int.mul_nonneg (by omega) ih

/-- Theorem 2: Universal Bernoulli inequality 1 + n * h ≤ (1 + h)^n ∀ h ≥ -1, ∀ n ∈ N! -/
theorem bernoulli_inequality_all_n (h : Int) (hh : -1 ≤ h) (n : Nat) :
    1 + (n : Int) * h ≤ intPow (1 + h) n := by
  induction n with
  | zero => simp only [intPow]; omega
  | succ m ih =>
    simp only [intPow]
    have h1 : 0 ≤ 1 + h := by omega
    have hmul : (1 + h) * (1 + (m : Int) * h) ≤ (1 + h) * intPow (1 + h) m :=
      Int.mul_le_mul_of_nonneg_left ih h1
    have hsq : 0 ≤ h * h := by
      by_cases hp : 0 ≤ h
      · exact Int.mul_nonneg hp hp
      · have hn : 0 ≤ -h := by omega
        have h2 := Int.mul_nonneg hn hn
        have heq : (-h) * (-h) = h * h := by grind
        omega
    have hmsq : 0 ≤ (m : Int) * (h * h) := Int.mul_nonneg (by omega) hsq
    have hexp : (1 + h) * (1 + (m : Int) * h) = 1 + ((m + 1 : Nat) : Int) * h + (m : Int) * (h * h) := by
      have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hc]; grind
    omega

/-- Theorem 3: Universal quadratic Bernoulli strengthening 2 + 2 n h + n(n-1) h^2 ≤ 2 (1+h)^n ∀ h ≥ 0! -/
theorem bernoulli_quadratic_bound_all_n (h : Int) (hh : 0 ≤ h) (n : Nat) :
    2 + 2 * (n : Int) * h + (n : Int) * ((n : Int) - 1) * (h * h) ≤ 2 * intPow (1 + h) n := by
  induction n with
  | zero => simp only [intPow]; omega
  | succ m ih =>
    simp only [intPow]
    have h1 : 0 ≤ 1 + h := by omega
    have hmul : (1 + h) * (2 + 2 * (m : Int) * h + (m : Int) * ((m : Int) - 1) * (h * h)) ≤
        (1 + h) * (2 * intPow (1 + h) m) :=
      Int.mul_le_mul_of_nonneg_left ih h1
    have h3 : 0 ≤ (m : Int) * ((m : Int) - 1) * (h * h * h) := by
      have hmm : 0 ≤ (m : Int) * ((m : Int) - 1) := by
        cases m with
        | zero => omega
        | succ k =>
          have hk : 0 ≤ ((k + 1 : Nat) : Int) := by omega
          have hk2 : 0 ≤ ((k + 1 : Nat) : Int) - 1 := by omega
          exact Int.mul_nonneg hk hk2
      have hhh : 0 ≤ h * h * h := Int.mul_nonneg (Int.mul_nonneg hh hh) hh
      exact Int.mul_nonneg hmm hhh
    have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    have hexp : (1 + h) * (2 + 2 * (m : Int) * h + (m : Int) * ((m : Int) - 1) * (h * h)) =
        (2 + 2 * ((m + 1 : Nat) : Int) * h + ((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) - 1) * (h * h)) +
        (m : Int) * ((m : Int) - 1) * (h * h * h) := by
      rw [hc]; grind
    have hcomm : (1 + h) * (2 * intPow (1 + h) m) = 2 * ((1 + h) * intPow (1 + h) m) := by grind
    omega

end D4DiscreteDiscreteDiscreteBernoulliInequalityAllNExactBridge
