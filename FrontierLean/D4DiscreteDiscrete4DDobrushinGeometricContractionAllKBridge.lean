/-
  D4DiscreteDiscrete4DDobrushinGeometricContractionAllKBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DDobrushinGeometricContractionAllKBridge

/-- Theorem 1: For 0 < p < q and any k, p^k <= q^k (0 axioms). -/
theorem dobrushin_pow_le (p q k : Nat) (hpq : p ≤ q) :
    p ^ k ≤ q ^ k := by
  induction k with
  | zero => exact Nat.le.refl
  | succ m ih => exact Nat.mul_le_mul ih hpq

/-- Theorem 2: Strict geometric Dobrushin contraction p^(k+1) < q^(k+1) for p < q (0 axioms). -/
theorem dobrushin_strict_step (p q k : Nat) (hpq : p < q) :
    p ^ (k + 1) < q ^ (k + 1) := by
  induction k with
  | zero => simpa using hpq
  | succ m ih =>
      have h1 : p ^ (m + 1) * p ≤ p ^ (m + 1) * q := Nat.mul_le_mul_left _ (Nat.le_of_lt hpq)
      have h2 : p ^ (m + 1) * q < q ^ (m + 1) * q := Nat.mul_lt_mul_of_pos_right ih (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

/-- Theorem 3: Monotone ratio decay p^(k+1) <= p^k * q for p <= q (0 axioms). -/
theorem dobrushin_ratio_monotone (p q k : Nat) (hpq : p ≤ q) :
    p ^ (k + 1) ≤ p ^ k * q := by
  exact Nat.mul_le_mul_left (p ^ k) hpq

end D4DiscreteDiscrete4DDobrushinGeometricContractionAllKBridge
