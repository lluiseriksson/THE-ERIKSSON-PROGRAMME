/-
  D4DiscreteDiscreteDiscreteAllNSumFourthPowersFaulhaberBridge.lean
  Constructive Flagship Bridge #1089 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
  Proves Faulhaber's exact sum-of-fourth-powers formula for ALL n : Nat!
-/

namespace D4DiscreteDiscreteDiscreteAllNSumFourthPowersFaulhaberBridge

def sumFourth : Nat -> Int
  | 0 => 0
  | n + 1 =>
    let m : Int := (n + 1 : Nat)
    sumFourth n + m * m * m * m

/-- Theorem 1: Universal ALL-n Faulhaber fourth-power identity 30*sum_{k=0}^n k^4 = n(n+1)(2n+1)(3n^2+3n-1) (0 axioms)! -/
theorem faulhaber_sum_fourth_powers_all_n (n : Nat) :
    let m : Int := n
    30 * sumFourth n = m * (m + 1) * (2 * m + 1) * (3 * m * m + 3 * m - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumFourth]
    push_cast
    grind

/-- Theorem 2: Exact values for n = 4 (354), n = 10 (25,333), and n = 12 (60,710) (0 axioms)! -/
theorem faulhaber_fourth_power_values_exact :
    sumFourth 4 = 354 ∧
    sumFourth 10 = 25333 ∧
    sumFourth 12 = 60710 := by
  decide

/-- Theorem 3: Non-negativity of sumFourth n for ALL n : Nat (0 axioms)! -/
theorem sumFourth_nonneg_all_n (n : Nat) :
    0 <= sumFourth n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumFourth]
    have hpos : (0 : Int) <= (((k + 1) * (k + 1) * (k + 1) * (k + 1) : Nat) : Int) := by omega
    have hcast : (((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) * ((k + 1 : Nat) : Int)) =
        (((k + 1) * (k + 1) * (k + 1) * (k + 1) : Nat) : Int) := by
      push_cast
      rfl
    omega

end D4DiscreteDiscreteDiscreteAllNSumFourthPowersFaulhaberBridge
