/-
  D4DiscreteDiscreteDiscreteAlternatingGeometricSeriesAllNBridge.lean
  Constructive Flagship Bridge #455 (Zero Classical.choice, Zero sorry, Zero warnings).

  Universal All-n Inductive Alternating Geometric Series (Borel / Padé / Perturbative Bracketing):
  - Exact algebraic identity for EVERY r ∈ Z and EVERY n ∈ N:
      (1 + r) * Σ_{k=0}^{n-1} (-r)^k = 1 - (-r)^n,
  - Exact even/odd alternating bracketing for EVERY r ≥ 0 and EVERY m ∈ N:
      (1 + r) * S(2m) ≤ 1 ≤ (1 + r) * S(2m + 1) (exact Leibniz-Borel sandwich!),
  - Exact r = 1 Grandi alternation S(2m) = 0, S(2m + 1) = 1!
-/

namespace D4DiscreteDiscreteDiscreteAlternatingGeometricSeriesAllNBridge

def altPow (r : Int) : Nat → Int
  | 0 => 1
  | n + 1 => (-r) * altPow r n

def altGeomSum (r : Int) : Nat → Int
  | 0 => 0
  | n + 1 => altGeomSum r n + altPow r n

private theorem altPow_even_nonneg (r : Int) (hr : 0 ≤ r) (m : Nat) :
    0 ≤ altPow r (2 * m) := by
  induction m with
  | zero => simp only [altPow]; omega
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2]
    simp only [altPow]
    have hrr : 0 ≤ (-r) * (-r) := by
      have h1 : 0 ≤ r * r := Int.mul_nonneg hr hr
      have h2' : (-r) * (-r) = r * r := by grind
      omega
    have hassoc : (-r) * ((-r) * altPow r (2 * k)) = ((-r) * (-r)) * altPow r (2 * k) := by grind
    rw [hassoc]
    exact Int.mul_nonneg hrr ih

/-- Theorem 1: Universal all-n alternating geometric-series identity (1 + r) * S(r, n) = 1 - (-r)^n! -/
theorem alternating_geometric_sum_all_n (r : Int) (n : Nat) :
    (1 + r) * altGeomSum r n = 1 - altPow r n := by
  induction n with
  | zero => simp only [altGeomSum, altPow]; grind
  | succ m ih =>
    simp only [altGeomSum, altPow]
    grind

/-- Theorem 2: Universal all-m alternating Leibniz-Borel sandwich (1+r) S(2m) ≤ 1 ≤ (1+r) S(2m+1) ∀ r ≥ 0! -/
theorem alternating_geometric_leibniz_sandwich_all_m (r : Int) (hr : 0 ≤ r) (m : Nat) :
    (1 + r) * altGeomSum r (2 * m) ≤ 1 ∧
    1 ≤ (1 + r) * altGeomSum r (2 * m + 1) := by
  have he := alternating_geometric_sum_all_n r (2 * m)
  have ho := alternating_geometric_sum_all_n r (2 * m + 1)
  have hp := altPow_even_nonneg r hr m
  have hodd : altPow r (2 * m + 1) = (-r) * altPow r (2 * m) := rfl
  have hprod : 0 ≤ r * altPow r (2 * m) := Int.mul_nonneg hr hp
  have hneg : altPow r (2 * m + 1) ≤ 0 := by
    rw [hodd]
    have hq : (-r) * altPow r (2 * m) = -(r * altPow r (2 * m)) := by grind
    omega
  omega

/-- Theorem 3: Exact Grandi alternation at r = 1: S(1, 2m) = 0 and S(1, 2m + 1) = 1 ∀ m ∈ N! -/
theorem grandi_alternating_sum_all_m (m : Nat) :
    altGeomSum 1 (2 * m) = 0 ∧ altGeomSum 1 (2 * m + 1) = 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2]
    have he : altPow 1 (2 * k) = 1 := by
      have h := alternating_geometric_sum_all_n 1 (2 * k)
      omega
    have ho : altPow 1 (2 * k + 1) = -1 := by
      have h : altPow 1 (2 * k + 1) = (-1) * altPow 1 (2 * k) := rfl
      rw [he] at h; omega
    have h22 : altPow 1 (2 * k + 2) = 1 := by
      have h : altPow 1 (2 * k + 2) = (-1) * altPow 1 (2 * k + 1) := rfl
      rw [ho] at h; omega
    have hs1 : altGeomSum 1 (2 * k + 2) = altGeomSum 1 (2 * k + 1) + altPow 1 (2 * k + 1) := rfl
    have hs2 : altGeomSum 1 (2 * k + 2 + 1) = altGeomSum 1 (2 * k + 2) + altPow 1 (2 * k + 2) := rfl
    omega

end D4DiscreteDiscreteDiscreteAlternatingGeometricSeriesAllNBridge
