/-
  D4DiscreteYoungConvexProductInequalityBridge.lean
  Constructive Flagship Bridge #285 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Algebraic Young / Peter-Paul & 3- and 4-Variable AM-GM Inequalities over Z:
  - Exact ε-weighted Young / Peter-Paul inequality: 2 p q a b <= p^2 a^2 + q^2 b^2 ∀ p, q, a, b ∈ Z,
  - Exact 3-variable cyclic AM-GM factorization:
      2 (a^3 + b^3 + c^3 - 3 a b c) = (a + b + c)((a - b)^2 + (b - c)^2 + (c - a)^2) >= 0 (a, b, c >= 0),
  - Exact 4-variable AM-GM inequality: 4 a b c d <= a^4 + b^4 + c^4 + d^4 for ALL a, b, c, d ∈ Z!
-/

namespace D4DiscreteYoungConvexProductInequalityBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

/-- Theorem 1: Exact ε-weighted Young / Peter-Paul inequality:
    2 * p * q * a * b <= (p * a)^2 + (q * b)^2 for ALL p, q, a, b ∈ Z! -/
theorem young_peter_paul_weighted (p q a b : Int) :
    2 * (p * a) * (q * b) ≤ (p * a) * (p * a) + (q * b) * (q * b) := by
  have hs := sq_nonneg (p * a - q * b)
  simp only [Int.mul_sub, Int.sub_mul] at hs
  rw [Int.mul_comm (q * b) (p * a)] at hs
  rw [Int.mul_assoc 2 (p * a) (q * b)]
  omega

/-- Theorem 2: Exact 3-variable algebraic AM-GM identity:
    2 * (a^3 + b^3 + c^3 - 3*a*b*c) = (a + b + c) * ((a - b)^2 + (b - c)^2 + (c - a)^2)! -/
theorem am_gm_three_variable_identity (a b c : Int) :
    2 * (a * (a * a) + b * (b * b) + c * (c * c) - 3 * (a * (b * c))) =
    (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have c3 : ∀ x y z : Int, x * (y * z) = y * (x * z) := Int.mul_left_comm
  rw [Int.mul_comm b a, Int.mul_comm c b, Int.mul_comm c a]
  rw [c3 b a a, c3 c a a, c3 c b b,
      c3 b a b, c3 c a b, c3 b a c, c3 c b c, c3 c a c]
  rw [Int.mul_comm b a, Int.mul_comm c a, Int.mul_comm c b]
  omega

/-- Theorem 3: Exact 3-variable AM-GM inequality: for ALL a, b, c >= 0,
    3 * a * b * c <= a^3 + b^3 + c^3! -/
theorem am_gm_three_variable_ineq (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    3 * (a * (b * c)) ≤ a * (a * a) + b * (b * b) + c * (c * c) := by
  have hid := am_gm_three_variable_identity a b c
  have s1 := sq_nonneg (a - b)
  have s2 := sq_nonneg (b - c)
  have s3 := sq_nonneg (c - a)
  have hprod : 0 ≤ (a + b + c) * ((a - b) * (a - b) + (b - c) * (b - c) + (c - a) * (c - a)) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-- Theorem 4: Exact 4-variable AM-GM inequality for ALL a, b, c, d ∈ Z:
    4 * a * b * c * d <= a^4 + b^4 + c^4 + d^4! -/
theorem am_gm_four_variable_ineq (a b c d : Int) :
    4 * ((a * b) * (c * d)) ≤
    (a * a) * (a * a) + (b * b) * (b * b) + (c * c) * (c * c) + (d * d) * (d * d) := by
  have s1 := sq_nonneg (a * a - b * b)
  have s2 := sq_nonneg (c * c - d * d)
  have s3 := sq_nonneg (a * b - c * d)
  simp only [Int.mul_sub, Int.sub_mul] at s1 s2 s3
  have e1 : a * b * (a * b) = (a * a) * (b * b) := by
    rw [Int.mul_assoc a b (a * b), Int.mul_left_comm b a b, ← Int.mul_assoc a a (b * b)]
  have e2 : c * d * (c * d) = (c * c) * (d * d) := by
    rw [Int.mul_assoc c d (c * d), Int.mul_left_comm d c d, ← Int.mul_assoc c c (d * d)]
  rw [e1, e2, Int.mul_comm (c * d) (a * b)] at s3
  rw [Int.mul_comm (b * b) (a * a)] at s1
  rw [Int.mul_comm (d * d) (c * c)] at s2
  omega

end D4DiscreteYoungConvexProductInequalityBridge
