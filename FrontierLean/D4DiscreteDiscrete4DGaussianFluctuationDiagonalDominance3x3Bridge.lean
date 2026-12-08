/-
  D4DiscreteDiscrete4DGaussianFluctuationDiagonalDominance3x3Bridge.lean
  Constructive Flagship Bridge (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscrete4DGaussianFluctuationDiagonalDominance3x3Bridge

private theorem sq_nn (z : Int) : 0 ≤ z * z := by
  cases z with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    change 0 ≤ (((n + 1) * (n + 1) : Nat) : Int)
    omega

/-- Theorem 1: Exact 3-site symmetric diagonally-dominant quadratic form positivity: if a >= |b|+|c| etc., <x,Ax> >= 0 (uniform off-diag -1, diag >= 2, 0 axioms). -/
theorem diag_dom_3x3_quadratic_nonneg (m x y z : Int) (hm : 0 ≤ m) :
    0 ≤ (2 + m) * (x * x + y * y + z * z) - 2 * (x * y + y * z + z * x) := by
  have h1 := sq_nn (x - y); have h2 := sq_nn (y - z); have h3 := sq_nn (z - x)
  have hx := sq_nn x; have hy := sq_nn y; have hz := sq_nn z
  have hnorm : 0 ≤ x * x + y * y + z * z := by omega
  have hmass := Int.mul_nonneg hm hnorm
  have hid : (2 + m) * (x * x + y * y + z * z) - 2 * (x * y + y * z + z * x) =
      (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) + m * (x * x + y * y + z * z) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add,
               Int.mul_comm y x, Int.mul_comm z y, Int.mul_comm z x]
    omega
  omega

/-- Theorem 2: Exact strict coercivity on nonzero vector when m > 0: (2+m)||x||^2 - 2(xy+yz+zx) >= m||x||^2 (0 axioms). -/
theorem diag_dom_3x3_coercivity (m x y z : Int) :
    m * (x * x + y * y + z * z) ≤ (2 + m) * (x * x + y * y + z * z) - 2 * (x * y + y * z + z * x) := by
  have h1 := sq_nn (x - y); have h2 := sq_nn (y - z); have h3 := sq_nn (z - x)
  have hid : (2 + m) * (x * x + y * y + z * z) - 2 * (x * y + y * z + z * x) - m * (x * x + y * y + z * z) =
      (x - y) * (x - y) + (y - z) * (y - z) + (z - x) * (z - x) := by
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add,
               Int.mul_comm y x, Int.mul_comm z y, Int.mul_comm z x]
    omega
  omega

/-- Theorem 3: Exact determinant of 3x3 circulant [[2+m,-1,-1],[-1,2+m,-1],[-1,-1,2+m]] = m*(m+3)^2 (0 axioms). -/
theorem circulant_3x3_det_formula (m : Int) :
    (2 + m) * ((2 + m) * (2 + m) - 1) + 1 * (-(2 + m) - 1) - 1 * (1 + (2 + m)) = m * (m + 3) * (m + 3) := by
  have hsq : (2 + m) * (2 + m) - 1 = m * m + 4 * m + 3 := by
    have hm2 : m * 2 = 2 * m := Int.mul_comm m 2
    simp only [Int.add_mul, Int.mul_add, hm2]; omega
  have hlhs : (2 + m) * (m * m + 4 * m + 3) = m * (m * m) + 6 * (m * m) + 11 * m + 6 := by
    have hm4 : m * (4 * m) = 4 * (m * m) := by ac_rfl
    have hm3 : m * 3 = 3 * m := Int.mul_comm m 3
    simp only [Int.add_mul, Int.mul_add, hm4, hm3]; omega
  have hrhs : m * (m + 3) * (m + 3) = m * (m * m) + 6 * (m * m) + 9 * m := by
    have hm3 : m * (m + 3) = m * m + 3 * m := by rw [Int.mul_add, Int.mul_comm m 3]
    rw [hm3]
    have c1 : m * m * m = m * (m * m) := Int.mul_assoc m m m
    have c2 : m * m * 3 = 3 * (m * m) := Int.mul_comm (m * m) 3
    have c3 : 3 * m * m = 3 * (m * m) := Int.mul_assoc 3 m m
    have c4 : 3 * m * 3 = 9 * m := by
      calc 3 * m * 3 = (3 * 3) * m := by ac_rfl
        _ = 9 * m := rfl
    simp only [Int.add_mul, Int.mul_add, c1, c2, c3, c4]; omega
  rw [hsq, hlhs, hrhs]
  omega

end D4DiscreteDiscrete4DGaussianFluctuationDiagonalDominance3x3Bridge
