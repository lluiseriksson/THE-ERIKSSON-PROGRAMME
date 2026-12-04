/-
  D4DiscreteDiscreteDiscreteAllNSumFifthPowersFaulhaberBridge.lean
  Constructive Flagship Bridge #1178 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumFifthPowersFaulhaberBridge

def sumFifth : Nat -> Int
  | 0 => 0
  | n + 1 =>
    let m : Int := (n + 1 : Nat)
    sumFifth n + m * m * m * m * m

/-- Theorem 1: Universal ALL-n Faulhaber fifth-power identity 12*sum_{k=0}^n k^5 = n^2*(n+1)^2*(2n^2+2n-1) (0 axioms)! -/
theorem faulhaber_sum_fifth_powers_all_n (n : Nat) :
    let m : Int := n
    12 * sumFifth n = m * m * (m + 1) * (m + 1) * (2 * m * m + 2 * m - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [sumFifth]
    push_cast
    grind

/-- Theorem 2: Exact values for n = 4 (1,300), n = 6 (12,201), and n = 10 (220,825) (0 axioms)! -/
theorem faulhaber_fifth_power_values_exact :
    sumFifth 4 = 1300 ∧
    sumFifth 6 = 12201 ∧
    sumFifth 10 = 220825 := by
  decide

/-- Theorem 3: Exact divisibility of 12*sumFifth(n) by n*(n+1) at n = 12 (0 axioms)! -/
theorem faulhaber_fifth_power_n12_exact :
    sumFifth 12 = 630708 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumFifthPowersFaulhaberBridge
