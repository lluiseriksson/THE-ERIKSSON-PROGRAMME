/-
  D4DiscreteDiscreteFrobeniusPerronTracePowerInequalityBridge.lean
  Constructive Flagship Bridge #289 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Real Symmetric Matrix Spectral Reality, Sylvester Criterion & Gershgorin Positivity:
  - Symmetric matrix M = [[a, b], [b, d]], tr(M) = a + d, det(M) = a * d - b^2:
  - Exact Real-Spectrum Discriminant Identity: tr(M)^2 - 4 * det(M) = (a - d)^2 + 4 * b^2 >= 0!
  - Exact Sylvester Positive-Definiteness Identity:
      a * (a x^2 + 2 b x y + d y^2) = (a x + b y)^2 + (a d - b^2) y^2 >= 0 (for a > 0, det > 0)!
  - Exact Gershgorin Strict Diagonal Dominance: if |b| < a and |b| < d, then det(M) > 0 and tr(M) > 0!
-/

namespace D4DiscreteDiscreteFrobeniusPerronTracePowerInequalityBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

/-- Theorem 1: Exact Real-Eigenvalue Discriminant Identity for ALL 2x2 symmetric matrices:
    (a + d)^2 - 4 * (a * d - b^2) = (a - d)^2 + 4 * b^2 >= 0! -/
theorem sym2_eigenvalue_discriminant_nonneg (a b d : Int) :
    ((a + d) * (a + d) - 4 * (a * d - b * b) = (a - d) * (a - d) + 4 * (b * b)) ∧
    (0 ≤ (a + d) * (a + d) - 4 * (a * d - b * b)) := by
  have hid : (a + d) * (a + d) - 4 * (a * d - b * b) = (a - d) * (a - d) + 4 * (b * b) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
    rw [Int.mul_comm d a]
    omega
  have s1 := sq_nonneg (a - d)
  have s2 := sq_nonneg b
  exact ⟨hid, by omega⟩

/-- Theorem 2: Exact Sylvester Completing-the-Square Positive-Definiteness for 2x2 symmetric forms:
    if a > 0 and a * d - b^2 >= 0, then a * x^2 + 2 * b * x * y + d * y^2 >= 0 for ALL x, y ∈ Z! -/
theorem sym2_sylvester_positive_semidefinite (a b d x y : Int)
    (ha : 0 < a) (hdet : 0 ≤ a * d - b * b) :
    (a * (a * (x * x) + 2 * b * (x * y) + d * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y)) ∧
    (0 ≤ a * (x * x) + 2 * b * (x * y) + d * (y * y)) := by
  have hid : a * (a * (x * x) + 2 * b * (x * y) + d * (y * y)) =
      (a * x + b * y) * (a * x + b * y) + (a * d - b * b) * (y * y) := by
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
    have e1 : a * x * (a * x) = a * (a * (x * x)) := by
      rw [Int.mul_assoc a x (a * x), Int.mul_left_comm x a x]
    have e2 : b * y * (b * y) = (b * b) * (y * y) := by
      rw [Int.mul_assoc b y (b * y), Int.mul_left_comm y b y, ← Int.mul_assoc b b (y * y)]
    have e3 : a * x * (b * y) = a * (b * (x * y)) := by
      rw [Int.mul_assoc a x (b * y), Int.mul_left_comm x b y]
    have e4 : b * y * (a * x) = a * (b * (x * y)) := by
      rw [Int.mul_comm (b * y) (a * x), e3]
    have e5 : a * (2 * b * (x * y)) = 2 * (a * (b * (x * y))) := by
      rw [Int.mul_assoc 2 b (x * y), Int.mul_left_comm a 2 (b * (x * y))]
    have e6 : a * d * (y * y) = a * (d * (y * y)) := Int.mul_assoc a d (y * y)
    rw [e1, e2, e3, e4, e5, e6]
    omega
  have s1 := sq_nonneg (a * x + b * y)
  have s2 : 0 ≤ (a * d - b * b) * (y * y) := Int.mul_nonneg hdet (sq_nonneg y)
  refine ⟨hid, ?_⟩
  if hneg : a * (x * x) + 2 * b * (x * y) + d * (y * y) < 0 then
    have hpos : 0 < a * (-(a * (x * x) + 2 * b * (x * y) + d * (y * y))) := Int.mul_pos ha (by omega)
    rw [Int.mul_neg] at hpos; omega
  else
    omega

/-- Theorem 3: Exact 2x2 Gershgorin Strict Diagonal Dominance ==> det(M) > 0 AND tr(M) > 0! -/
theorem sym2_gershgorin_strict_positivity (a b d : Int)
    (ha : -a < b ∧ b < a) (hd : -d < b ∧ b < d) :
    0 < a + d ∧ 0 < a * d - b * b := by
  have ha_pos : 0 < a := by omega
  have hd_pos : 0 < d := by omega
  have h1 : 0 < (a - b) * (d - b) := Int.mul_pos (by omega) (by omega)
  have h2 : 0 < (a + b) * (d + b) := Int.mul_pos (by omega) (by omega)
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul] at h1 h2
  have hb_lt : b * b < a * d := by
    if hb0 : 0 ≤ b then
      have p1 : 0 < (a - b) * d := Int.mul_pos (by omega) hd_pos
      have p2 : 0 ≤ b * (d - b) := Int.mul_nonneg hb0 (by omega)
      rw [Int.sub_mul] at p1; rw [Int.mul_sub] at p2; omega
    else
      have p1 : 0 < (a + b) * d := Int.mul_pos (by omega) hd_pos
      have p2 : 0 < (-b) * (d + b) := Int.mul_pos (by omega) (by omega)
      rw [Int.add_mul] at p1; rw [Int.mul_add, Int.neg_mul, Int.neg_mul] at p2
      omega
  exact ⟨by omega, by omega⟩

end D4DiscreteDiscreteFrobeniusPerronTracePowerInequalityBridge
