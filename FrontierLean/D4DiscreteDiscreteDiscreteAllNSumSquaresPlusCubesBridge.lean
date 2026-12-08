/-
  D4DiscreteDiscreteDiscreteAllNSumSquaresPlusCubesBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNSumSquaresPlusCubesBridge

def sumTriLin : Nat → Nat
  | 0 => 0
  | n + 1 => sumTriLin n + (n + 1) * (n + 1) * (n + 2)

/-- Theorem 1: Exact all-n sum of k^2*(k+1) = k^3 + k^2: 12 * sum_{k=1}^n k^2*(k+1) = n*(n+1)*(n+2)*(3n+1) (0 axioms). -/
theorem sum_k2_k1_all_n (n : Nat) :
    12 * sumTriLin n = n * (n + 1) * (n + 2) * (3 * n + 1) := by
  induction n with
  | zero => simp [sumTriLin]
  | succ k ih =>
      simp only [sumTriLin]
      rw [Nat.mul_add, ih]
      have ha2 : k + 1 + 1 = k + 2 := rfl
      have ha3 : k + 1 + 2 = k + 3 := rfl
      rw [ha2, ha3]
      have f1 : k * (k + 1) * (k + 2) * (3 * k + 1) =
          ((k + 1) * (k + 2)) * (k * (3 * k + 1)) := by ac_rfl
      have f2 : 12 * ((k + 1) * (k + 1) * (k + 2)) =
          ((k + 1) * (k + 2)) * (12 * (k + 1)) := by ac_rfl
      have f3 : (k + 1) * (k + 2) * (k + 3) * (3 * (k + 1) + 1) =
          ((k + 1) * (k + 2)) * ((k + 3) * (3 * (k + 1) + 1)) := by ac_rfl
      rw [f1, f2, f3, ← Nat.mul_add]
      congr 1
      have h3k : k * (3 * k) = 3 * (k * k) := by ac_rfl
      have hk4 : k * 4 = 4 * k := Nat.mul_comm k 4
      have hr : 3 * (k + 1) + 1 = 3 * k + 4 := by omega
      rw [hr]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, h3k, hk4]
      omega

/-- Theorem 2: Exact concrete check n=5: 2 + 12 + 36 + 80 + 150 = 280 = 10 * 28 (perfect-scaled!, 0 axioms). -/
theorem sum_k2_k1_n5_is_280 :
    sumTriLin 5 = 280 ∧ 2 + 12 + 36 + 80 + 150 = 280 ∧ 10 * 28 = 280 := by
  decide

/-- Theorem 3: Exact check n=6: 280 + 252 = 532 (0 axioms). -/
theorem sum_k2_k1_n6_is_532 :
    sumTriLin 6 = 532 ∧ 280 + 252 = 532 := by
  decide

end D4DiscreteDiscreteDiscreteAllNSumSquaresPlusCubesBridge
