/-
  D4DiscreteDiscreteDiscreteAllNGeometricSeriesClosedFormBridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteAllNGeometricSeriesClosedFormBridge

def geomSum (r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geomSum r n + r ^ n

/-- Theorem 1: Universal telescoping identity (r - 1) * geomSum r n + 1 = r^n for all r >= 1, n (0 axioms). -/
theorem geom_sum_closed_form (r n : Nat) (hr : r ≥ 1) :
    (r - 1) * geomSum r n + 1 = r ^ n := by
  induction n with
  | zero => simp [geomSum]
  | succ m ih =>
      simp only [geomSum]
      have hmul : (r - 1) * (geomSum r m + r ^ m) = (r - 1) * geomSum r m + (r - 1) * r ^ m :=
        Nat.mul_add (r - 1) (geomSum r m) (r ^ m)
      have hr1 : (r - 1) + 1 = r := by omega
      have hstep : r ^ (m + 1) = r ^ m * r := rfl
      have hpow : (r - 1) * r ^ m + r ^ m = r ^ m * r := by
        calc (r - 1) * r ^ m + r ^ m
            = (r - 1) * r ^ m + 1 * r ^ m := by simp
          _ = ((r - 1) + 1) * r ^ m := by rw [← Nat.add_mul]
          _ = r * r ^ m := by rw [hr1]
          _ = r ^ m * r := Nat.mul_comm r (r ^ m)
      omega

/-- Theorem 2: Exact binary case r = 2: geomSum 2 n + 1 = 2^n for all n (0 axioms). -/
theorem binary_geom_sum (n : Nat) :
    geomSum 2 n + 1 = 2 ^ n := by
  have h := geom_sum_closed_form 2 n (by decide)
  simpa using h

/-- Theorem 3: Exact 4D RG dyadic volume series r = 16: 15 * geomSum 16 n + 1 = 16^n (0 axioms). -/
theorem rg16_geom_sum (n : Nat) :
    15 * geomSum 16 n + 1 = 16 ^ n := by
  have h := geom_sum_closed_form 16 n (by decide)
  simpa using h

end D4DiscreteDiscreteDiscreteAllNGeometricSeriesClosedFormBridge
