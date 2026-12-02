/-
  D4DiscreteZ3PottsClockModelCenterPhaseBridge.lean
  Constructive Flagship Bridge #223 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact Eisenstein integer ring Z[ω] (ω^2 + ω + 1 = 0) underlying SU(3) Z_3 center symmetry:
  - Exact Eisenstein norm N(a + b ω) = a^2 - a b + b^2 >= 0 (4 N = (2a - b)^2 + 3 b^2 >= 0!),
  - Exact norm multiplicativity N(x * y) = N(x) * N(y) for ALL x, y ∈ Z[ω],
  - Exact Z_3 center cube-root identity ω^3 = 1 and N(1) = N(ω) = N(ω^2) = 1,
  - Exact zero-norm characterization N(x) = 0 <==> x = 0 (Z[ω] is an integral domain!).
-/

namespace D4DiscreteZ3PottsClockModelCenterPhaseBridge

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have h2 : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using h2

private theorem sq_zero_iff (x : Int) (h : x * x = 0) : x = 0 := by
  if hx : x = 0 then exact hx
  else if hp : 0 < x then
    have := Int.mul_pos hp hp; omega
  else
    have hn : 0 < -x := by omega
    have h2 := Int.mul_pos hn hn
    rw [Int.neg_mul_neg] at h2; omega

/-- Exact Eisenstein integer a + b*ω (ω^2 + ω + 1 = 0). -/
structure Eis where
  a : Int
  b : Int
  deriving DecidableEq

def Eis.one : Eis := ⟨1, 0⟩
def Eis.omega : Eis := ⟨0, 1⟩
def Eis.omega2 : Eis := ⟨-1, -1⟩

/-- Multiplication in Z[ω]: (a + b ω)(c + d ω) = (a c - b d) + (a d + b c - b d) ω. -/
def Eis.mul (x y : Eis) : Eis :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Exact Eisenstein norm N(a + b ω) = a^2 - a b + b^2. -/
def Eis.norm (x : Eis) : Int := x.a * x.a - x.a * x.b + x.b * x.b

/-- Theorem 1: Exact Z_3 center group structure in Z[ω]:
    ω^2 = -1 - ω, ω^3 = 1, and N(1) = N(ω) = N(ω^2) = 1. -/
theorem eisenstein_z3_center_group_exact :
    (Eis.mul Eis.omega Eis.omega = Eis.omega2) ∧
    (Eis.mul Eis.omega Eis.omega2 = Eis.one) ∧
    (Eis.norm Eis.one = 1) ∧
    (Eis.norm Eis.omega = 1) ∧
    (Eis.norm Eis.omega2 = 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 2: Exact non-negativity of the Eisenstein norm via 4 N(a, b) = (2a - b)^2 + 3 b^2 >= 0! -/
theorem eisenstein_norm_nonneg (x : Eis) :
    (4 * Eis.norm x = (2 * x.a - x.b) * (2 * x.a - x.b) + 3 * (x.b * x.b)) ∧
    (0 ≤ Eis.norm x) := by
  cases x with
  | mk a b =>
    have hid : 4 * (a * a - a * b + b * b) = (2 * a - b) * (2 * a - b) + 3 * (b * b) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
      have e1 : 2 * a * (2 * a) = 4 * (a * a) := by
        rw [Int.mul_assoc 2 a (2 * a), Int.mul_left_comm a 2 a, ← Int.mul_assoc 2 2]; rfl
      have e2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
      have e3 : b * (2 * a) = 2 * (a * b) := by
        rw [Int.mul_left_comm b 2 a, Int.mul_comm b a]
      rw [e1, e2, e3]
      omega
    have s1 := sq_nonneg (2 * a - b)
    have s2 := sq_nonneg b
    exact ⟨hid, by simp only [Eis.norm]; omega⟩

/-- Theorem 3: Exact Eisenstein norm zero characterization: N(x) = 0  <==>  x = 0! -/
theorem eisenstein_norm_zero_iff (x : Eis) :
    Eis.norm x = 0 ↔ x = ⟨0, 0⟩ := by
  constructor
  · intro h
    have hid := (eisenstein_norm_nonneg x).1
    cases x with
    | mk a b =>
      simp only [Eis.norm] at h hid
      have s1 := sq_nonneg (2 * a - b)
      have s2 := sq_nonneg b
      have hb0 : b * b = 0 := by omega
      have hb : b = 0 := sq_zero_iff b hb0
      have ha0 : (2 * a - b) * (2 * a - b) = 0 := by omega
      have hab : 2 * a - b = 0 := sq_zero_iff (2 * a - b) ha0
      have ha : a = 0 := by omega
      rw [ha, hb]
  · intro h
    rw [h]
    rfl

private theorem brahmagupta3 (u1 v1 u2 v2 : Int) :
    (u1 * u1 + 3 * (v1 * v1)) * (u2 * u2 + 3 * (v2 * v2)) =
    (u1 * u2 - 3 * (v1 * v2)) * (u1 * u2 - 3 * (v1 * v2)) +
    3 * ((u1 * v2 + v1 * u2) * (u1 * v2 + v1 * u2)) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have sq : ∀ p q : Int, (p * q) * (p * q) = (p * p) * (q * q) := by
    intro p q; rw [Int.mul_assoc p q (p * q), Int.mul_left_comm q p q, ← Int.mul_assoc p p (q * q)]
  have e1 : u1 * u2 * (3 * (v1 * v2)) = 3 * (u1 * u2 * (v1 * v2)) :=
    Int.mul_left_comm (u1 * u2) 3 (v1 * v2)
  have e2 : 3 * (v1 * v2) * (u1 * u2) = 3 * (u1 * u2 * (v1 * v2)) := by
    rw [Int.mul_assoc 3 (v1 * v2) (u1 * u2), Int.mul_comm (v1 * v2) (u1 * u2)]
  have e3 : 3 * (v1 * v2) * (3 * (v1 * v2)) = 9 * ((v1 * v1) * (v2 * v2)) := by
    rw [Int.mul_assoc 3 (v1 * v2), Int.mul_left_comm (v1 * v2) 3 (v1 * v2),
        ← Int.mul_assoc 3 3, sq v1 v2]; rfl
  have e4 : u1 * u1 * (3 * (v2 * v2)) = 3 * ((u1 * u1) * (v2 * v2)) :=
    Int.mul_left_comm (u1 * u1) 3 (v2 * v2)
  have e5 : 3 * (v1 * v1) * (u2 * u2) = 3 * ((v1 * v1) * (u2 * u2)) :=
    Int.mul_assoc 3 (v1 * v1) (u2 * u2)
  have e6 : 3 * (v1 * v1) * (3 * (v2 * v2)) = 9 * ((v1 * v1) * (v2 * v2)) := by
    rw [Int.mul_assoc 3 (v1 * v1), Int.mul_left_comm (v1 * v1) 3 (v2 * v2), ← Int.mul_assoc 3 3]; rfl
  have e7 : u1 * v2 * (v1 * u2) = u1 * u2 * (v1 * v2) := by
    rw [Int.mul_assoc u1 v2 (v1 * u2), Int.mul_comm v1 u2, Int.mul_left_comm v2 u2 v1,
        ← Int.mul_assoc u1 u2 (v2 * v1), Int.mul_comm v2 v1]
  have e8 : v1 * u2 * (u1 * v2) = u1 * u2 * (v1 * v2) := by
    rw [Int.mul_comm (v1 * u2) (u1 * v2), e7]
  rw [sq u1 u2, sq u1 v2, sq v1 u2, e1, e2, e3, e4, e5, e6, e7, e8]
  omega

/-- Theorem 4: Exact Eisenstein norm multiplicativity N(x * y) = N(x) * N(y) for ALL x, y ∈ Z[ω]! -/
theorem eisenstein_norm_multiplicative (x y : Eis) :
    Eis.norm (Eis.mul x y) = Eis.norm x * Eis.norm y := by
  have hx := (eisenstein_norm_nonneg x).1
  have hy := (eisenstein_norm_nonneg y).1
  have hxy := (eisenstein_norm_nonneg (Eis.mul x y)).1
  cases x with
  | mk a b =>
    cases y with
    | mk c d =>
      have h16 : 16 * (Eis.norm ⟨a, b⟩ * Eis.norm ⟨c, d⟩) =
          (4 * Eis.norm ⟨a, b⟩) * (4 * Eis.norm ⟨c, d⟩) := by
        rw [Int.mul_assoc 4 (Eis.norm ⟨a, b⟩), Int.mul_left_comm (Eis.norm ⟨a, b⟩) 4,
            ← Int.mul_assoc 4 4]; rfl
      have hP : (2 * a - b) * (2 * c - d) - 3 * (b * d) =
          2 * (2 * (a * c - b * d) - (a * d + b * c - b * d)) := by
        simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
        have f1 : 2 * a * (2 * c) = 4 * (a * c) := by
          rw [Int.mul_assoc 2 a (2 * c), Int.mul_left_comm a 2 c, ← Int.mul_assoc 2 2]; rfl
        have f2 : 2 * a * d = 2 * (a * d) := Int.mul_assoc 2 a d
        have f3 : b * (2 * c) = 2 * (b * c) := Int.mul_left_comm b 2 c
        rw [f1, f2, f3]
        omega
      have hQ : (2 * a - b) * d + b * (2 * c - d) = 2 * (a * d + b * c - b * d) := by
        simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
        have f2 : 2 * a * d = 2 * (a * d) := Int.mul_assoc 2 a d
        have f3 : b * (2 * c) = 2 * (b * c) := Int.mul_left_comm b 2 c
        rw [f2, f3]
        omega
      have hB := brahmagupta3 (2 * a - b) b (2 * c - d) d
      rw [← hx, ← hy, ← h16, hP, hQ] at hB
      have sq2 : ∀ t : Int, (2 * t) * (2 * t) = 4 * (t * t) := by
        intro t; rw [Int.mul_assoc 2 t (2 * t), Int.mul_left_comm t 2 t, ← Int.mul_assoc 2 2]; rfl
      rw [sq2, sq2] at hB
      change 4 * Eis.norm (Eis.mul ⟨a, b⟩ ⟨c, d⟩) =
        (2 * (a * c - b * d) - (a * d + b * c - b * d)) * (2 * (a * c - b * d) - (a * d + b * c - b * d)) +
        3 * ((a * d + b * c - b * d) * (a * d + b * c - b * d)) at hxy
      omega

end D4DiscreteZ3PottsClockModelCenterPhaseBridge
