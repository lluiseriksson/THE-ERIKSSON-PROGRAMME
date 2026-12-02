/-
  D4DiscreteYangMillsBianchiCovariantIdentitySU2Bridge.lean
  Constructive Flagship Bridge #191 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Non-Abelian su(2) Lie-algebra / infinitesimal Bianchi identity over Z^3:
  - Exact antisymmetry [A, B] = -[B, A] and [A, A] = 0,
  - Exact su(2) Jacobi / covariant Bianchi identity:
      [A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0  for ALL A, B, C ∈ Z^3,
  - Exact Killing-form adjoint invariance ⟨[A, B], C⟩ = ⟨A, [B, C]⟩,
  - Exact Lagrange / Yang-Mills commutator energy identity:
      ‖[A, B]‖^2 + ⟨A, B⟩^2 = ‖A‖^2 * ‖B‖^2  (so non-Abelian potential V_YM = ‖[A, B]‖^2 >= 0!).
-/

namespace D4DiscreteYangMillsBianchiCovariantIdentitySU2Bridge

structure Su2 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def Su2.zero : Su2 := ⟨0, 0, 0⟩
def Su2.add (u v : Su2) : Su2 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def Su2.neg (u : Su2) : Su2 := ⟨-u.x, -u.y, -u.z⟩
def Su2.dot (u v : Su2) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def Su2.normSq (u : Su2) : Int := Su2.dot u u
def Su2.bracket (u v : Su2) : Su2 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

private theorem Su2.ext {u v : Su2} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only at hx hy hz; rw [hx, hy, hz]

/-- Theorem 1: Exact su(2) Lie-bracket antisymmetry [A, B] = -[B, A] and [A, A] = 0. -/
theorem su2_bracket_antisymmetric (A B : Su2) :
    (Su2.bracket A B = Su2.neg (Su2.bracket B A)) ∧ (Su2.bracket A A = Su2.zero) := by
  cases A with
  | mk ax ay az =>
    cases B with
    | mk bx by_ bz =>
      constructor
      · apply Su2.ext <;>
        · simp only [Su2.bracket, Su2.neg]
          first
          | (rw [Int.mul_comm by_ az, Int.mul_comm bz ay]; omega)
          | (rw [Int.mul_comm bz ax, Int.mul_comm bx az]; omega)
          | (rw [Int.mul_comm bx ay, Int.mul_comm by_ ax]; omega)
      · apply Su2.ext <;>
        · simp only [Su2.bracket, Su2.zero]
          first
          | (rw [Int.mul_comm az ay]; omega)
          | (rw [Int.mul_comm ax az]; omega)
          | (rw [Int.mul_comm ay ax]; omega)

/-- Theorem 2: Exact non-Abelian su(2) Jacobi / infinitesimal Bianchi identity:
    [A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0 for ALL A, B, C ∈ su(2). -/
theorem su2_jacobi_bianchi_identity (A B C : Su2) :
    Su2.add (Su2.add (Su2.bracket A (Su2.bracket B C))
                     (Su2.bracket B (Su2.bracket C A)))
            (Su2.bracket C (Su2.bracket A B)) = Su2.zero := by
  cases A with
  | mk ax ay az =>
    cases B with
    | mk bx by_ bz =>
      cases C with
      | mk cx cy cz =>
        apply Su2.ext
        · simp only [Su2.add, Su2.bracket, Su2.zero, Int.mul_sub]
          have s : ∀ p q r : Int, p * (q * r) = r * (p * q) := by
            intro p q r; rw [Int.mul_comm p (q * r), Int.mul_comm q r, Int.mul_assoc, Int.mul_comm q p]
          have t : ∀ p q r : Int, p * (q * r) = q * (p * r) := Int.mul_left_comm
          have p1 : by_ * (cx * ay) = ay * (by_ * cx) := by rw [s, t]
          have p2 : by_ * (cy * ax) = ax * (by_ * cy) := by rw [s, t]
          have p3 : bz * (cz * ax) = ax * (bz * cz) := by rw [s, t]
          have p4 : bz * (cx * az) = az * (bz * cx) := by rw [s, t]
          have q1 : cy * (ax * by_) = ax * (by_ * cy) := by rw [Int.mul_comm cy, Int.mul_assoc, Int.mul_comm by_ cy]
          have q2 : cy * (ay * bx) = ay * (bx * cy) := by rw [t cy ay bx, Int.mul_comm cy bx]
          have q3 : cz * (az * bx) = az * (bx * cz) := by rw [t cz az bx, Int.mul_comm cz bx]
          have q4 : cz * (ax * bz) = ax * (bz * cz) := by rw [Int.mul_comm cz, Int.mul_assoc, Int.mul_comm bz cz]
          rw [p1, p2, p3, p4, q1, q2, q3, q4]
          omega
        · simp only [Su2.add, Su2.bracket, Su2.zero, Int.mul_sub]
          have s : ∀ p q r : Int, p * (q * r) = r * (p * q) := by
            intro p q r; rw [Int.mul_comm p (q * r), Int.mul_comm q r, Int.mul_assoc, Int.mul_comm q p]
          have t : ∀ p q r : Int, p * (q * r) = q * (p * r) := Int.mul_left_comm
          have p1 : bz * (cy * az) = az * (bz * cy) := by rw [s, t]
          have p2 : bz * (cz * ay) = ay * (bz * cz) := by rw [s, t]
          have p3 : bx * (cx * ay) = ay * (bx * cx) := by rw [s, t]
          have p4 : bx * (cy * ax) = ax * (bx * cy) := by rw [s, t]
          have q1 : cz * (ay * bz) = ay * (bz * cz) := by rw [Int.mul_comm cz, Int.mul_assoc, Int.mul_comm bz cz]
          have q2 : cz * (az * by_) = az * (by_ * cz) := by rw [t cz az by_, Int.mul_comm cz by_]
          have q3 : cx * (ax * by_) = ax * (by_ * cx) := by rw [t cx ax by_, Int.mul_comm cx by_]
          have q4 : cx * (ay * bx) = ay * (bx * cx) := by rw [Int.mul_comm cx, Int.mul_assoc, Int.mul_comm bx cx]
          have r1 : az * (bz * cy) = az * (bz * cy) := rfl
          have r2 : ax * (bx * cy) = ax * (bx * cy) := rfl
          have r3 : az * (by_ * cz) = az * (by_ * cz) := rfl
          have r4 : ax * (by_ * cx) = ax * (by_ * cx) := rfl
          rw [p1, p2, p3, p4, q1, q2, q3, q4]
          omega
        · simp only [Su2.add, Su2.bracket, Su2.zero, Int.mul_sub]
          have s : ∀ p q r : Int, p * (q * r) = r * (p * q) := by
            intro p q r; rw [Int.mul_comm p (q * r), Int.mul_comm q r, Int.mul_assoc, Int.mul_comm q p]
          have t : ∀ p q r : Int, p * (q * r) = q * (p * r) := Int.mul_left_comm
          have p1 : bx * (cz * ax) = ax * (bx * cz) := by rw [s, t]
          have p2 : bx * (cx * az) = az * (bx * cx) := by rw [s, t]
          have p3 : by_ * (cy * az) = az * (by_ * cy) := by rw [s, t]
          have p4 : by_ * (cz * ay) = ay * (by_ * cz) := by rw [s, t]
          have q1 : cx * (az * bx) = az * (bx * cx) := by rw [Int.mul_comm cx, Int.mul_assoc, Int.mul_comm bx cx]
          have q2 : cx * (ax * bz) = ax * (bz * cx) := by rw [t cx ax bz, Int.mul_comm cx bz]
          have q3 : cy * (ay * bz) = ay * (bz * cy) := by rw [t cy ay bz, Int.mul_comm cy bz]
          have q4 : cy * (az * by_) = az * (by_ * cy) := by rw [Int.mul_comm cy, Int.mul_assoc, Int.mul_comm by_ cy]
          rw [p1, p2, p3, p4, q1, q2, q3, q4]
          omega

/-- Theorem 3: Exact Killing-form adjoint gauge invariance ⟨[A, B], C⟩ = ⟨A, [B, C]⟩. -/
theorem su2_killing_form_adjoint_invariant (A B C : Su2) :
    Su2.dot (Su2.bracket A B) C = Su2.dot A (Su2.bracket B C) := by
  cases A with
  | mk ax ay az =>
    cases B with
    | mk bx by_ bz =>
      cases C with
      | mk cx cy cz =>
        simp only [Su2.dot, Su2.bracket, Int.sub_mul, Int.mul_sub]
        have s : ∀ p q r : Int, p * q * r = r * (p * q) := fun p q r => Int.mul_comm (p * q) r
        have h1 : ay * bz * cx = ay * (bz * cx) := Int.mul_assoc _ _ _
        have h2 : az * by_ * cx = az * (by_ * cx) := Int.mul_assoc _ _ _
        have h3 : az * bx * cy = az * (bx * cy) := Int.mul_assoc _ _ _
        have h4 : ax * bz * cy = ax * (bz * cy) := Int.mul_assoc _ _ _
        have h5 : ax * by_ * cz = ax * (by_ * cz) := Int.mul_assoc _ _ _
        have h6 : ay * bx * cz = ay * (bx * cz) := Int.mul_assoc _ _ _
        rw [h1, h2, h3, h4, h5, h6]
        rw [Int.mul_comm by_ cx, Int.mul_comm bz cx, Int.mul_comm bz cy]
        omega

/-- Theorem 4: Exact Lagrange / Yang-Mills commutator norm identity:
    ‖[A, B]‖^2 + ⟨A, B⟩^2 = ‖A‖^2 * ‖B‖^2 for ALL A, B ∈ su(2). -/
theorem su2_yang_mills_lagrange_commutator_norm (A B : Su2) :
    Su2.normSq (Su2.bracket A B) + Su2.dot A B * Su2.dot A B =
      Su2.normSq A * Su2.normSq B := by
  cases A with
  | mk ax ay az =>
    cases B with
    | mk bx by_ bz =>
      simp only [Su2.normSq, Su2.dot, Su2.bracket, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      have sq4 : ∀ u v : Int, (u * v) * (u * v) = (u * u) * (v * v) := by
        intro u v
        rw [Int.mul_assoc u v (u * v), Int.mul_left_comm v u v, ← Int.mul_assoc u u (v * v)]
      have cr4 : ∀ u1 u2 v1 v2 : Int, (u1 * v1) * (u2 * v2) = (u1 * u2) * (v1 * v2) := by
        intro u1 u2 v1 v2
        rw [Int.mul_assoc u1 v1 (u2 * v2), Int.mul_left_comm v1 u2 v2, ← Int.mul_assoc u1 u2 (v1 * v2)]
      rw [sq4 ay bz, sq4 az by_, sq4 az bx, sq4 ax bz, sq4 ax by_, sq4 ay bx,
          sq4 ax bx, sq4 ay by_, sq4 az bz]
      rw [cr4 ay az bz by_, cr4 az ay by_ bz,
          cr4 az ax bx bz, cr4 ax az bz bx,
          cr4 ax ay by_ bx, cr4 ay ax bx by_,
          cr4 ax ay bx by_, cr4 ay ax by_ bx,
          cr4 ax az bx bz, cr4 az ax bz bx,
          cr4 ay az by_ bz, cr4 az ay bz by_]
      rw [Int.mul_comm az ay, Int.mul_comm bz by_, Int.mul_comm ax az, Int.mul_comm bx bz,
          Int.mul_comm ay ax, Int.mul_comm by_ bx]
      omega

end D4DiscreteYangMillsBianchiCovariantIdentitySU2Bridge
