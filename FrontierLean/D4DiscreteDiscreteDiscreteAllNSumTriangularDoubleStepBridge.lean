/-
  D4DiscreteDiscreteDiscreteAllNSumTriangularDoubleStepBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumTriangularDoubleStepBridge

/-- Theorem 1: Exact all-n identity: T_{2n} = 3*T_n + T_{n-1} (doubled: 2n*(2n+1) = 3*n*(n+1) + (n-1)*n, 0 axioms). -/
theorem triangular_double_index_all_n (n : Nat) (hn : n ≥ 1) :
    2 * n * (2 * n + 1) = 3 * (n * (n + 1)) + (n - 1) * n := by
  cases n with
  | zero => omega
  | succ m =>
      have h1 : m + 1 - 1 = m := by omega
      rw [h1]
      have h2m : 2 * (m + 1) * (2 * (m + 1) + 1) = 4 * (m * m) + 10 * m + 6 := by
        have c1 : 2 * m * (2 * m) = 4 * (m * m) := by
          calc 2 * m * (2 * m) = (2 * 2) * (m * m) := by ac_rfl
            _ = 4 * (m * m) := rfl
        have c2 : 2 * m * 3 = 6 * m := by
          calc 2 * m * 3 = (2 * 3) * m := by ac_rfl
            _ = 6 * m := rfl
        have c3 : 2 * (2 * m) = 4 * m := by omega
        have hs : 2 * (m + 1) = 2 * m + 2 := by omega
        have ht : 2 * m + 2 + 1 = 2 * m + 3 := rfl
        rw [hs, ht]
        simp only [Nat.add_mul, Nat.mul_add, c1, c2, c3]
        omega
      have hr : 3 * ((m + 1) * (m + 1 + 1)) + m * (m + 1) = 4 * (m * m) + 10 * m + 6 := by
        have hm2 : m * 2 = 2 * m := Nat.mul_comm m 2
        have ha : m + 1 + 1 = m + 2 := rfl
        rw [ha]
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, hm2]
        omega
      rw [h2m, hr]

/-- Theorem 2: Exact all-n identity: T_{2n+1} = 3*T_n + T_{n+1} (doubled, 0 axioms). -/
theorem triangular_double_plus_one_all_n (n : Nat) :
    (2 * n + 1) * (2 * n + 2) = 3 * (n * (n + 1)) + (n + 1) * (n + 2) := by
  have c1 : 2 * n * (2 * n) = 4 * (n * n) := by
    calc 2 * n * (2 * n) = (2 * 2) * (n * n) := by ac_rfl
      _ = 4 * (n * n) := rfl
  have c2 : 2 * n * 2 = 4 * n := by
    calc 2 * n * 2 = (2 * 2) * n := by ac_rfl
      _ = 4 * n := rfl
  have c3 : n * 2 = 2 * n := Nat.mul_comm n 2
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, c1, c2, c3]
  omega

/-- Theorem 3: Concrete check at n=12: T_24 = 300 = 3*78 + 66 & T_25 = 325 = 3*78 + 91 (0 axioms). -/
theorem triangular_double_concrete_300_325 :
    3 * 78 + 66 = 300 ∧ 3 * 78 + 91 = 325 ∧ 24 * 25 / 2 = 300 ∧ 25 * 26 / 2 = 325 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumTriangularDoubleStepBridge
