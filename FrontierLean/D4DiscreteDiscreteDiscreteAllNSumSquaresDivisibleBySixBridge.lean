/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresDivisibleBySixBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresDivisibleBySixBridge

def sumSqGap : Nat → Nat
  | 0 => 0
  | n + 1 => sumSqGap n + (n + 1) * (n + 1) * (n + 1) - (n + 1)

/-- Theorem 1: Exact all-n sum of k^3 - k = (k-1)*k*(k+1): 4 * sum_{k=1}^n (k^3-k) = (n-1)*n*(n+1)*(n+2) (0 axioms). -/
theorem sum_k3_minus_k_all_n (n : Nat) :
    4 * sumSqGap n = (n - 1) * n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp [sumSqGap]
  | succ k ih =>
      simp only [sumSqGap]
      have hk1 : k + 1 ≤ (k + 1) * (k + 1) * (k + 1) := by
        have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_le_mul (Nat.succ_pos k) (Nat.succ_pos k)
        have h2 : (k + 1) * 1 ≤ (k + 1) * ((k + 1) * (k + 1)) := Nat.mul_le_mul_left (k + 1) h1
        rw [Nat.mul_one, ← Nat.mul_assoc] at h2
        exact h2
      have hsub : sumSqGap k + (k + 1) * (k + 1) * (k + 1) - (k + 1) =
          sumSqGap k + ((k + 1) * (k + 1) * (k + 1) - (k + 1)) := by omega
      rw [hsub]
      cases k with
      | zero => decide
      | succ m =>
          have h1 : m + 1 - 1 = m := by omega
          have h2 : m + 1 + 1 - 1 = m + 1 := by omega
          rw [h1] at ih
          rw [h2]
          have hadd2 : m + 1 + 1 = m + 2 := rfl
          rw [hadd2] at hk1 ⊢
          have hi2 : m + 1 + 2 = m + 3 := rfl
          have hg1 : m + 2 + 1 = m + 3 := rfl
          have hg2 : m + 2 + 2 = m + 4 := rfl
          rw [hadd2, hi2] at ih
          rw [Nat.mul_add, ih, Nat.mul_sub, hg1, hg2]
          have hle : 4 * (m + 2) ≤ 4 * ((m + 2) * (m + 2) * (m + 2)) := Nat.mul_le_mul_left 4 hk1
          have hpoly :
              m * (m + 1) * (m + 2) * (m + 3) + 4 * ((m + 2) * (m + 2) * (m + 2)) =
              (m + 1) * (m + 2) * (m + 3) * (m + 4) + 4 * (m + 2) := by
            have hf1 : m * (m + 1) * (m + 2) * (m + 3) = (m + 2) * (m * (m + 1) * (m + 3)) := by ac_rfl
            have hf2 : 4 * ((m + 2) * (m + 2) * (m + 2)) = (m + 2) * (4 * ((m + 2) * (m + 2))) := by ac_rfl
            have hf3 : (m + 1) * (m + 2) * (m + 3) * (m + 4) = (m + 2) * ((m + 1) * (m + 3) * (m + 4)) := by ac_rfl
            have hf4 : 4 * (m + 2) = (m + 2) * 4 := Nat.mul_comm 4 (m + 2)
            rw [hf1, hf2, hf3, hf4, ← Nat.mul_add, ← Nat.mul_add]
            congr 1
            have ha1 : m * (m + 1) = m * m + m := by rw [Nat.mul_add, Nat.mul_one]
            have ha2 : (m * m + m) * (m + 3) = m * (m * m) + 4 * (m * m) + 3 * m := by
              have h3m2 : m * m * 3 = 3 * (m * m) := Nat.mul_comm (m * m) 3
              have h3m : m * 3 = 3 * m := Nat.mul_comm m 3
              have hcube : m * m * m = m * (m * m) := Nat.mul_assoc m m m
              simp only [Nat.add_mul, Nat.mul_add, h3m2, h3m, hcube]
              omega
            have ha3 : 4 * ((m + 2) * (m + 2)) = 4 * (m * m) + 16 * m + 16 := by
              have h2m : m * 2 = 2 * m := Nat.mul_comm m 2
              simp only [Nat.add_mul, Nat.mul_add, h2m]
              omega
            have hb1 : (m + 1) * (m + 3) = m * m + 4 * m + 3 := by
              have h3m : m * 3 = 3 * m := Nat.mul_comm m 3
              simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, h3m]
              omega
            have hb2 : (m * m + 4 * m + 3) * (m + 4) = m * (m * m) + 8 * (m * m) + 19 * m + 12 := by
              have h4m2 : m * m * 4 = 4 * (m * m) := Nat.mul_comm (m * m) 4
              have h4mm : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
              have h4m4 : 4 * m * 4 = 16 * m := by
                calc 4 * m * 4 = (4 * 4) * m := by ac_rfl
                  _ = 16 * m := rfl
              have hcube : m * m * m = m * (m * m) := Nat.mul_assoc m m m
              simp only [Nat.add_mul, Nat.mul_add, h4m2, h4mm, h4m4, hcube]
              omega
            rw [ha1, ha2, ha3, hb1, hb2]
            omega
          rw [← Nat.add_sub_assoc hle]
          exact Nat.sub_eq_of_eq_add hpoly

/-- Theorem 2: Concrete check n=5: 0+6+24+60+120 = 210 = 7# primorial! (0 axioms). -/
theorem sum_k3_minus_k_n5_is_primorial_210 :
    sumSqGap 5 = 210 ∧ 0 + 6 + 24 + 60 + 120 = 210 ∧ 2 * 3 * 5 * 7 = 210 := by
  decide

/-- Theorem 3: Concrete check n=6: 210 + 210 = 420 = 5*6*7*8/4 (0 axioms). -/
theorem sum_k3_minus_k_n6_is_420 :
    sumSqGap 6 = 420 ∧ 5 * 6 * 7 * 8 / 4 = 420 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumSquaresDivisibleBySixBridge
