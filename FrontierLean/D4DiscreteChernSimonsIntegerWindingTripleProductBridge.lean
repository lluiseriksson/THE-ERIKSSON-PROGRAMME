/-
  D4DiscreteChernSimonsIntegerWindingTripleProductBridge.lean
  Constructive Flagship Bridge #279 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 3x3 Determinant / Scalar Triple Product det3(u, v, w) = u · (v × w) (Chern-Simons & Baryon ε_{abc}):
  - Exact cyclic invariance det3(u, v, w) = det3(v, w, u) = det3(w, u, v),
  - Exact odd-swap antisymmetry det3(v, u, w) = -det3(u, v, w) and vanishing det3(u, u, w) = 0,
  - Exact linearity in first slot det3(s*u1 + t*u2, v, w) = s*det3(u1, v, w) + t*det3(u2, v, w),
  - Exact canonical right-handed Z^3 orientation det3(e1, e2, e3) = 1!
-/

namespace D4DiscreteChernSimonsIntegerWindingTripleProductBridge

structure V3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def det3 (u v w : V3) : Int :=
  u.x * (v.y * w.z - v.z * w.y) -
  u.y * (v.x * w.z - v.z * w.x) +
  u.z * (v.x * w.y - v.y * w.x)

def linComb (s : Int) (u1 : V3) (t : Int) (u2 : V3) : V3 :=
  ⟨s * u1.x + t * u2.x, s * u1.y + t * u2.y, s * u1.z + t * u2.z⟩

/-- Theorem 1: Exact cyclic invariance det3(u, v, w) = det3(v, w, u) for ALL u, v, w ∈ Z^3! -/
theorem det3_cyclic_invariant (u v w : V3) :
    det3 u v w = det3 v w u := by
  cases u with
  | mk ux uy uz =>
    cases v with
    | mk vx vy vz =>
      cases w with
      | mk wx wy wz =>
        simp only [det3, Int.mul_sub]
        have s : ∀ a b c : Int, a * (b * c) = b * (c * a) := by
          intro a b c; rw [Int.mul_comm a (b * c), Int.mul_assoc]
        rw [s ux vy wz, s ux vz wy, s uy vx wz, s uy vz wx, s uz vx wy, s uz vy wx]
        rw [Int.mul_comm wz ux, Int.mul_comm wy ux, Int.mul_comm wz uy,
            Int.mul_comm wx uy, Int.mul_comm wy uz, Int.mul_comm wx uz]
        omega

/-- Theorem 2: Exact exchange antisymmetry det3(v, u, w) = -det3(u, v, w) & alternating vanishing det3(u, u, w) = 0! -/
theorem det3_antisymmetric_and_alternating (u v w : V3) :
    (det3 v u w = -det3 u v w) ∧ (det3 u u w = 0) := by
  have hanti : det3 v u w = -det3 u v w := by
    cases u with
    | mk ux uy uz =>
      cases v with
      | mk vx vy vz =>
        cases w with
        | mk wx wy wz =>
          simp only [det3, Int.mul_sub]
          have c : ∀ a b c : Int, a * (b * c) = b * (a * c) := Int.mul_left_comm
          rw [c vx uy wz, c vx uz wy, c vy ux wz, c vy uz wx, c vz ux wy, c vz uy wx]
          omega
  have halt : det3 u u w = 0 := by
    have h := det3_cyclic_invariant u u w
    have h2 : det3 u u w = -det3 u u w := by
      cases u with
      | mk ux uy uz =>
        cases w with
        | mk wx wy wz =>
          simp only [det3, Int.mul_sub]
          have c : ∀ a b c : Int, a * (b * c) = b * (a * c) := Int.mul_left_comm
          rw [c ux uy wz, c ux uz wy, c uy uz wx]
          omega
    omega
  exact ⟨hanti, halt⟩

/-- Theorem 3: Exact multilinearity in the first vector det3(s u1 + t u2, v, w) = s det3(u1,v,w) + t det3(u2,v,w)! -/
theorem det3_linear_first_slot (s t : Int) (u1 u2 v w : V3) :
    det3 (linComb s u1 t u2) v w = s * det3 u1 v w + t * det3 u2 v w := by
  cases u1; cases u2; cases v; cases w
  simp only [det3, linComb, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc]
  omega

/-- Theorem 4: Exact canonical right-handed Z^3 orientation det3(e1, e2, e3) = +1 (0 axioms)! -/
theorem det3_canonical_orientation :
    det3 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = 1 := by
  rfl

end D4DiscreteChernSimonsIntegerWindingTripleProductBridge
