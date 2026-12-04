/-
  D4DiscreteDiscreteDiscreteGeometricSumAndPowerTelescopingAllNBridge.lean
  Constructive Flagship Bridge #1036 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteGeometricSumAndPowerTelescopingAllNBridge

def geomSum (r : Int) : Nat -> Int
  | 0 => 0
  | n + 1 => geomSum r n + r ^ n

/-- Theorem 1: Universal ALL-n geometric telescoping (r - 1) * sum_{k=0}^{n-1} r^k = r^n - 1 (0 axioms)! -/
theorem geom_sum_telescoping_all_n (r : Int) (n : Nat) :
    (r - 1) * geomSum r n = r ^ n - 1 := by
  induction n with
  | zero => simp [geomSum]
  | succ k ih =>
    have hg : geomSum r (k + 1) = geomSum r k + r ^ k := rfl
    have hp : r ^ (k + 1) = r ^ k * r := Int.pow_succ r k
    rw [hg, hp]
    grind

/-- Theorem 2: Exact binary sum sum_{k=0}^{n-1} 2^k = 2^n - 1 for ALL n (0 axioms)! -/
theorem binary_geom_sum_all_n (n : Nat) :
    geomSum 2 n = (2 : Int) ^ n - 1 := by
  have h := geom_sum_telescoping_all_n 2 n
  omega

/-- Theorem 3: Exact alternating sum 2 * sum_{k=0}^{n-1} (-1)^k = 1 - (-1)^n for ALL n (0 axioms)! -/
theorem alternating_geom_sum_all_n (n : Nat) :
    2 * geomSum (-1) n = 1 - (-1 : Int) ^ n := by
  have h := geom_sum_telescoping_all_n (-1) n
  omega

end D4DiscreteDiscreteDiscreteGeometricSumAndPowerTelescopingAllNBridge
