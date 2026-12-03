/-
  D4DiscreteSymmetricBilinearPolarizationIdentityBridge.lean
  Constructive Flagship Bridge #287 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 4D Euclidean Hilbert-Space Geometry over Z^4:
  - Exact Parallelogram Law ‖u + v‖^2 + ‖u - v‖^2 = 2 (‖u‖^2 + ‖v‖^2),
  - Exact Polarization Identity 4 ⟨u, v⟩ = ‖u + v‖^2 - ‖u - v‖^2,
  - Exact 4D Lagrange / 6-Plane Bivector Cauchy-Schwarz Defect Identity:
      ‖u‖^2 ‖v‖^2 - ⟨u, v⟩^2 = ∑_{0 <= i < j <= 3} (u_i v_j - u_j v_i)^2 >= 0!
  - Immediate quadratic triangle bound ‖u + v‖^2 <= 2 ‖u‖^2 + 2 ‖v‖^2!
-/

namespace D4DiscreteSymmetricBilinearPolarizationIdentityBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

structure R4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

def R4.add (u v : R4) : R4 := ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩
def R4.sub (u v : R4) : R4 := ⟨u.x0 - v.x0, u.x1 - v.x1, u.x2 - v.x2, u.x3 - v.x3⟩
def R4.dot (u v : R4) : Int := u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3
def R4.normSq (u : R4) : Int := R4.dot u u

/-- Theorem 1: Exact 4D Parallelogram Law ‖u + v‖^2 + ‖u - v‖^2 = 2 (‖u‖^2 + ‖v‖^2)! -/
theorem r4_parallelogram_law (u v : R4) :
    R4.normSq (R4.add u v) + R4.normSq (R4.sub u v) = 2 * (R4.normSq u + R4.normSq v) := by
  cases u with
  | mk u0 u1 u2 u3 =>
    cases v with
    | mk v0 v1 v2 v3 =>
      simp only [R4.normSq, R4.dot, R4.add, R4.sub, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      rw [Int.mul_comm v0 u0, Int.mul_comm v1 u1, Int.mul_comm v2 u2, Int.mul_comm v3 u3]
      omega

/-- Theorem 2: Exact 4D Polarization Identity 4 ⟨u, v⟩ = ‖u + v‖^2 - ‖u - v‖^2! -/
theorem r4_polarization_identity (u v : R4) :
    4 * R4.dot u v = R4.normSq (R4.add u v) - R4.normSq (R4.sub u v) := by
  cases u with
  | mk u0 u1 u2 u3 =>
    cases v with
    | mk v0 v1 v2 v3 =>
      simp only [R4.normSq, R4.dot, R4.add, R4.sub, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      rw [Int.mul_comm v0 u0, Int.mul_comm v1 u1, Int.mul_comm v2 u2, Int.mul_comm v3 u3]
      omega

/-- Theorem 3: Exact 4D Lagrange / 6-Plane Bivector Identity & Cauchy-Schwarz Inequality:
    ‖u‖^2 * ‖v‖^2 - ⟨u, v⟩^2 = ∑_{0 <= i < j <= 3} (u_i v_j - u_j v_i)^2 >= 0! -/
theorem r4_lagrange_six_plane_cauchy_schwarz (u v : R4) :
    (R4.normSq u * R4.normSq v - R4.dot u v * R4.dot u v =
      (u.x0 * v.x1 - u.x1 * v.x0) * (u.x0 * v.x1 - u.x1 * v.x0) +
      (u.x0 * v.x2 - u.x2 * v.x0) * (u.x0 * v.x2 - u.x2 * v.x0) +
      (u.x0 * v.x3 - u.x3 * v.x0) * (u.x0 * v.x3 - u.x3 * v.x0) +
      (u.x1 * v.x2 - u.x2 * v.x1) * (u.x1 * v.x2 - u.x2 * v.x1) +
      (u.x1 * v.x3 - u.x3 * v.x1) * (u.x1 * v.x3 - u.x3 * v.x1) +
      (u.x2 * v.x3 - u.x3 * v.x2) * (u.x2 * v.x3 - u.x3 * v.x2)) ∧
    (R4.dot u v * R4.dot u v ≤ R4.normSq u * R4.normSq v) := by
  cases u with
  | mk u0 u1 u2 u3 =>
    cases v with
    | mk v0 v1 v2 v3 =>
      have hid : R4.normSq ⟨u0, u1, u2, u3⟩ * R4.normSq ⟨v0, v1, v2, v3⟩ -
          R4.dot ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ * R4.dot ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩ =
          (u0 * v1 - u1 * v0) * (u0 * v1 - u1 * v0) +
          (u0 * v2 - u2 * v0) * (u0 * v2 - u2 * v0) +
          (u0 * v3 - u3 * v0) * (u0 * v3 - u3 * v0) +
          (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
          (u1 * v3 - u3 * v1) * (u1 * v3 - u3 * v1) +
          (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) := by
        simp only [R4.normSq, R4.dot, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
        have sq : ∀ a b : Int, (a * b) * (a * b) = (a * a) * (b * b) := by
          intro a b; rw [Int.mul_assoc a b (a * b), Int.mul_left_comm b a b, ← Int.mul_assoc a a (b * b)]
        have cr : ∀ a b p q : Int, (a * p) * (b * q) = (a * b) * (p * q) := by
          intro a b p q; rw [Int.mul_assoc a p (b * q), Int.mul_left_comm p b q, ← Int.mul_assoc a b (p * q)]
        rw [sq u0 v0, sq u1 v1, sq u2 v2, sq u3 v3,
            sq u0 v1, sq u1 v0, sq u0 v2, sq u2 v0, sq u0 v3, sq u3 v0,
            sq u1 v2, sq u2 v1, sq u1 v3, sq u3 v1, sq u2 v3, sq u3 v2]
        rw [cr u0 u1 v0 v1, cr u1 u0 v1 v0, cr u0 u2 v0 v2, cr u2 u0 v2 v0,
            cr u0 u3 v0 v3, cr u3 u0 v3 v0, cr u1 u2 v1 v2, cr u2 u1 v2 v1,
            cr u1 u3 v1 v3, cr u3 u1 v3 v1, cr u2 u3 v2 v3, cr u3 u2 v3 v2,
            cr u0 u1 v1 v0, cr u1 u0 v0 v1, cr u0 u2 v2 v0, cr u2 u0 v0 v2,
            cr u0 u3 v3 v0, cr u3 u0 v0 v3, cr u1 u2 v2 v1, cr u2 u1 v1 v2,
            cr u1 u3 v3 v1, cr u3 u1 v1 v3, cr u2 u3 v3 v2, cr u3 u2 v2 v3]
        rw [Int.mul_comm u1 u0, Int.mul_comm u2 u0, Int.mul_comm u3 u0,
            Int.mul_comm u2 u1, Int.mul_comm u3 u1, Int.mul_comm u3 u2,
            Int.mul_comm v1 v0, Int.mul_comm v2 v0, Int.mul_comm v3 v0,
            Int.mul_comm v2 v1, Int.mul_comm v3 v1, Int.mul_comm v3 v2]
        omega
      have s01 := sq_nonneg (u0 * v1 - u1 * v0); have s02 := sq_nonneg (u0 * v2 - u2 * v0)
      have s03 := sq_nonneg (u0 * v3 - u3 * v0); have s12 := sq_nonneg (u1 * v2 - u2 * v1)
      have s13 := sq_nonneg (u1 * v3 - u3 * v1); have s23 := sq_nonneg (u2 * v3 - u3 * v2)
      exact ⟨hid, by omega⟩

/-- Theorem 4: Exact 4D squared triangle inequality ‖u + v‖^2 <= 2 ‖u‖^2 + 2 ‖v‖^2! -/
theorem r4_squared_triangle_bound (u v : R4) :
    R4.normSq (R4.add u v) ≤ 2 * R4.normSq u + 2 * R4.normSq v := by
  have hp := r4_parallelogram_law u v
  have hnn : 0 ≤ R4.normSq (R4.sub u v) := by
    simp only [R4.normSq, R4.dot]
    have s0 := sq_nonneg (R4.sub u v).x0; have s1 := sq_nonneg (R4.sub u v).x1
    have s2 := sq_nonneg (R4.sub u v).x2; have s3 := sq_nonneg (R4.sub u v).x3
    omega
  omega

end D4DiscreteSymmetricBilinearPolarizationIdentityBridge
