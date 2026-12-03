/-
  D4DiscreteBianchiYangMillsIdentitySu2Bridge.lean
  Constructive Flagship Bridge #245 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact non-Abelian su(2) Lie algebra structure underlying the Yang-Mills Bianchi identity:
  - Lie bracket [u, v] = u × v on Z^3 ≅ su(2), Killing form ⟨u, v⟩ = u·v,
  - Exact antisymmetry [u, v] = -[v, u] and [u, u] = 0,
  - Exact Jacobi identity [u, [v, w]] + [v, [w, u]] + [w, [u, v]] = 0 (non-Abelian Bianchi core!),
  - Exact ad-invariance of the Killing pairing ⟨[u, v], w⟩ = ⟨u, [v, w]⟩,
  - Exact vector triple-product (BAC-CAB) identity [u, [v, w]] = ⟨u, w⟩ v - ⟨u, v⟩ w!
-/

namespace D4DiscreteBianchiYangMillsIdentitySu2Bridge

structure Su2 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

private theorem Su2.ext {u v : Su2}
    (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp only at hx hy hz; rw [hx, hy, hz]

def Su2.zero : Su2 := ⟨0, 0, 0⟩
def Su2.add (u v : Su2) : Su2 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def Su2.sub (u v : Su2) : Su2 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩
def Su2.neg (u : Su2) : Su2 := ⟨-u.x, -u.y, -u.z⟩
def Su2.smul (s : Int) (u : Su2) : Su2 := ⟨s * u.x, s * u.y, s * u.z⟩
def Su2.dot (u v : Su2) : Int := u.x * v.x + u.y * v.y + u.z * v.z
def Su2.bracket (u v : Su2) : Su2 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Theorem 1: Exact su(2) antisymmetry [u, v] = -[v, u] and nilpotency [u, u] = 0! -/
theorem su2_bracket_antisymmetric (u v : Su2) :
    (Su2.bracket u v = Su2.neg (Su2.bracket v u)) ∧
    (Su2.bracket u u = Su2.zero) := by
  cases u with
  | mk ux uy uz =>
    cases v with
    | mk vx vy vz =>
      constructor
      · apply Su2.ext
        · simp only [Su2.bracket, Su2.neg]; rw [Int.mul_comm vy uz, Int.mul_comm vz uy]; omega
        · simp only [Su2.bracket, Su2.neg]; rw [Int.mul_comm vz ux, Int.mul_comm vx uz]; omega
        · simp only [Su2.bracket, Su2.neg]; rw [Int.mul_comm vx uy, Int.mul_comm vy ux]; omega
      · apply Su2.ext
        · simp only [Su2.bracket, Su2.zero]; rw [Int.mul_comm uz uy]; omega
        · simp only [Su2.bracket, Su2.zero]; rw [Int.mul_comm ux uz]; omega
        · simp only [Su2.bracket, Su2.zero]; rw [Int.mul_comm uy ux]; omega

/-- Theorem 2: Exact su(2) BAC-CAB triple-product identity:
    [u, [v, w]] = ⟨u, w⟩ v - ⟨u, v⟩ w for ALL u, v, w ∈ su(2)! -/
theorem su2_bac_cab_identity (u v w : Su2) :
    Su2.bracket u (Su2.bracket v w) =
    Su2.sub (Su2.smul (Su2.dot u w) v) (Su2.smul (Su2.dot u v) w) := by
  cases u with
  | mk ux uy uz =>
    cases v with
    | mk vx vy vz =>
      cases w with
      | mk wx wy wz =>
        have c3 : ∀ a b c : Int, a * (b * c) = b * (a * c) := Int.mul_left_comm
        apply Su2.ext
        · simp only [Su2.bracket, Su2.sub, Su2.smul, Su2.dot, Int.mul_sub, Int.add_mul, Int.mul_assoc]
          rw [c3 uy vx wy, c3 uy vy wx, c3 uz vz wx, c3 uz vx wz,
              Int.mul_comm wx vx, Int.mul_comm wy vx, Int.mul_comm wz vx,
              c3 uy vx wy, c3 uz vx wz]
          omega
        · simp only [Su2.bracket, Su2.sub, Su2.smul, Su2.dot, Int.mul_sub, Int.add_mul, Int.mul_assoc]
          rw [c3 uz vy wz, c3 uz vz wy, c3 ux vx wy, c3 ux vy wx,
              Int.mul_comm wx vy, Int.mul_comm wy vy, Int.mul_comm wz vy,
              c3 ux vy wx, c3 uz vy wz]
          omega
        · simp only [Su2.bracket, Su2.sub, Su2.smul, Su2.dot, Int.mul_sub, Int.add_mul, Int.mul_assoc]
          rw [c3 ux vz wx, c3 ux vx wz, c3 uy vy wz, c3 uy vz wy,
              Int.mul_comm wx vz, Int.mul_comm wy vz, Int.mul_comm wz vz,
              c3 ux vz wx, c3 uy vz wy]
          omega

/-- Theorem 3: Exact non-Abelian su(2) Jacobi Identity (Yang-Mills Bianchi identity core!):
    [u, [v, w]] + [v, [w, u]] + [w, [u, v]] = 0 for ALL u, v, w ∈ su(2)! -/
theorem su2_jacobi_identity (u v w : Su2) :
    Su2.add (Su2.add (Su2.bracket u (Su2.bracket v w))
                     (Su2.bracket v (Su2.bracket w u)))
            (Su2.bracket w (Su2.bracket u v)) = Su2.zero := by
  rw [su2_bac_cab_identity u v w, su2_bac_cab_identity v w u, su2_bac_cab_identity w u v]
  have dcomm : ∀ p q : Su2, Su2.dot p q = Su2.dot q p := by
    intro p q
    cases p with
    | mk px py pz =>
      cases q with
      | mk qx qy qz =>
        simp only [Su2.dot]
        rw [Int.mul_comm px qx, Int.mul_comm py qy, Int.mul_comm pz qz]
  rw [dcomm v u, dcomm w v, dcomm w u]
  cases u; cases v; cases w
  apply Su2.ext <;> simp only [Su2.add, Su2.sub, Su2.smul, Su2.zero] <;> omega

/-- Theorem 4: Exact ad-invariance of the su(2) Killing pairing ⟨[u, v], w⟩ = ⟨u, [v, w]⟩! -/
theorem su2_killing_ad_invariance (u v w : Su2) :
    Su2.dot (Su2.bracket u v) w = Su2.dot u (Su2.bracket v w) := by
  cases u with
  | mk ux uy uz =>
    cases v with
    | mk vx vy vz =>
      cases w with
      | mk wx wy wz =>
        simp only [Su2.dot, Su2.bracket, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
        have s : ∀ a b c : Int, a * (b * c) = b * (a * c) := Int.mul_left_comm
        rw [s uy vz wx, s uz vy wx, s uz vx wy, s ux vz wy, s ux vy wz, s uy vx wz]
        rw [Int.mul_comm vz (uy * wx), Int.mul_comm vy (uz * wx),
            Int.mul_comm vx (uz * wy), Int.mul_comm vz (ux * wy),
            Int.mul_comm vy (ux * wz), Int.mul_comm vx (uy * wz)]
        simp only [Int.mul_assoc]
        rw [s uy wx vz, s uz wx vy, s uz wy vx, s ux wy vz, s ux wz vy, s uy wz vx]
        rw [Int.mul_comm wx (uy * vz), Int.mul_comm wx (uz * vy),
            Int.mul_comm wy (uz * vx), Int.mul_comm wy (ux * vz),
            Int.mul_comm wz (ux * vy), Int.mul_comm wz (uy * vx)]
        omega

end D4DiscreteBianchiYangMillsIdentitySu2Bridge
