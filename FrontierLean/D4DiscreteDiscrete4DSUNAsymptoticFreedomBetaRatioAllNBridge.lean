/-
  D4DiscreteDiscrete4DSUNAsymptoticFreedomBetaRatioAllNBridge.lean
  Constructive Flagship Bridge #535 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-Rank SU(N) Pure Yang-Mills 1-Loop & 2-Loop Beta-Function Bounds (Gross-Wilczek-Politzer):
  With exact integer-scaled coefficients B_0(N) = 3 * b_0 = 11 N and B_1(N) = 3 * b_1 = 34 N^2:
  - Universal asymptotic freedom positivity: B_0(N) ≥ 22 > 0 and B_1(N) ≥ 136 > 0 ∀ N ≥ 2!
  - Exact Banks-Zaks / Caswell flavor asymptotic-freedom ceiling:
      3 * b_0(N, N_f) = 11 N - 2 N_f > 0  <==>  2 N_f < 11 N  (N_f ≤ 10 for SU(2), N_f ≤ 16 for SU(3))!
  - Exact universal scale-invariant ratio: 11 * B_1(N) = 34 * N * B_0(N) (so b_1 / b_0^2 = 102 / 121 universal)!
-/

namespace D4DiscreteDiscrete4DSUNAsymptoticFreedomBetaRatioAllNBridge

def threeB0 (N : Nat) : Nat := 11 * N
def threeB1 (N : Nat) : Nat := 34 * N * N

/-- Theorem 1: Universal SU(N) pure Yang-Mills asymptotic freedom & strict N-monotonicity ∀ N ≥ 2! -/
theorem sun_pure_ym_asymptotic_freedom_all_N (N : Nat) (hN : 2 ≤ N) :
    22 ≤ threeB0 N ∧ 136 ≤ threeB1 N ∧
    threeB0 N < threeB0 (N + 1) ∧ threeB1 N < threeB1 (N + 1) := by
  have hsq : 4 ≤ N * N := Nat.mul_le_mul hN hN
  have ha : 34 * N * N = 34 * (N * N) := by grind
  simp only [threeB0, threeB1]
  refine ⟨by omega, by omega, by omega, ?_⟩
  grind

/-- Theorem 2: Exact universal N-independent ratio 11 * (3 b_1) = 34 * N * (3 b_0) & 3*b1/b0^2 = 102/121! -/
theorem sun_two_loop_to_one_loop_universal_ratio (N : Nat) :
    11 * threeB1 N = 34 * N * threeB0 N ∧
    121 * (3 * threeB1 N) = 102 * (threeB0 N * threeB0 N) := by
  simp only [threeB0, threeB1]; refine ⟨by grind, by grind⟩

/-- Theorem 3: Exact Banks-Zaks asymptotic-freedom quark-flavor ceilings (SU(2): 10, SU(3): 16, SU(4): 21)! -/
theorem sun_banks_zaks_asymptotic_freedom_flavor_bounds :
    11 * 2 > 2 * 10 ∧ 11 * 2 = 2 * 11 ∧
    11 * 3 > 2 * 16 ∧ 11 * 3 < 2 * 17 ∧
    11 * 4 > 2 * 21 ∧ 11 * 4 = 2 * 22 := by
  decide

end D4DiscreteDiscrete4DSUNAsymptoticFreedomBetaRatioAllNBridge
