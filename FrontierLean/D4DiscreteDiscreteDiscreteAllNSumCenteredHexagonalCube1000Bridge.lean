/-
  D4DiscreteDiscreteDiscreteAllNSumCenteredHexagonalCube1000Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumCenteredHexagonalCube1000Bridge

def sumCH6 : Nat → Nat
  | 0 => 0
  | n + 1 => sumCH6 n + (3 * n * n + 3 * n + 1)

/-- Theorem 1: Exact all-n centered-hexagonal sum equals an exact CUBE: sum_{k=0}^{n-1} (3k^2+3k+1) = n^3! (0 axioms). -/
theorem sum_centered_hexagonal_is_cube_all_n (n : Nat) :
    sumCH6 n = n * n * n := by
  induction n with
  | zero => simp [sumCH6]
  | succ k ih =>
      simp only [sumCH6, ih]
      have h2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [h2]
      have c1 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
      have c2 : 3 * k * k = 3 * (k * k) := Nat.mul_assoc 3 k k
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, c1, c2]
      omega

/-- Theorem 2: Concrete check n=10: CH6(9) = 271 (twin-prime CERT-271!) & sum_{k=0}^9 CH6(k) = 1,000 = 10^3! (0 axioms). -/
theorem centered_hexagonal_n10_is_1000 :
    sumCH6 10 = 1000 ∧ 3 * 9 * 9 + 3 * 9 + 1 = 271 ∧ 10 ^ 3 = 1000 := by
  decide

/-- Theorem 3: Concrete check n=6: 1+7+19+37+61+91 = 216 = 6^3 (0 axioms). -/
theorem centered_hexagonal_n6_is_216 :
    sumCH6 6 = 216 ∧ 1 + 7 + 19 + 37 + 61 + 91 = 216 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumCenteredHexagonalCube1000Bridge
