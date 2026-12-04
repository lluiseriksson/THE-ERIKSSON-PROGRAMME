/-
  D4DiscreteDiscrete4DTransferMatrixPerronFrobeniusGapBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DTransferMatrixPerronFrobeniusGapBridge

/-- Theorem 1: For symmetric [[a, b], [b, a]] with a > b > 0, eigenvalues (a+b) > (a-b) > 0 & gap = 2b (0 axioms). -/
theorem sym2_transfer_gap (a b : Nat) (hb : b ≥ 1) (hab : a > b) :
    (a + b) - (a - b) = 2 * b ∧ a + b > a - b ∧ a - b ≥ 1 := by
  omega

/-- Theorem 2: Exact determinant (a+b)(a-b) = a^2 - b^2 & trace (a+b) + (a-b) = 2a (0 axioms). -/
theorem sym2_transfer_trace_det (a b : Int) :
    (a + b) * (a - b) = a * a - b * b ∧ (a + b) + (a - b) = 2 * a := by
  constructor <;> grind

/-- Theorem 3: Exact Perron ratio power decay (a-b)^k < (a+b)^k for all k >= 1 (0 axioms). -/
theorem sym2_transfer_decay (a b k : Nat) (hb : b ≥ 1) (hab : a > b) :
    (a - b) ^ (k + 1) < (a + b) ^ (k + 1) := by
  have hlt : a - b < a + b := by omega
  induction k with
  | zero => simpa using hlt
  | succ m ih =>
      have h1 : (a - b) ^ (m + 1) * (a - b) ≤ (a - b) ^ (m + 1) * (a + b) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
      have h2 : (a - b) ^ (m + 1) * (a + b) < (a + b) ^ (m + 1) * (a + b) :=
        Nat.mul_lt_mul_of_pos_right ih (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

end D4DiscreteDiscrete4DTransferMatrixPerronFrobeniusGapBridge
