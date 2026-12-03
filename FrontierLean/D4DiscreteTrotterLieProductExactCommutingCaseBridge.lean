/-
  D4DiscreteTrotterLieProductExactCommutingCaseBridge.lean
  Constructive Flagship Bridge #298 (Zero Classical.choice, Zero sorry, Zero warnings).

  Exact 2x2 Matrix Commutator [A, B] = A B - B A & Lie-Trotter Commutativity Theorem:
  - Exact square-of-sum commutator defect: (A + B)^2 = A^2 + A B + B A + B^2,
    so (A + B)^2 - (A^2 + 2 A B + B^2) = [B, A]!
  - Exact commuting power product: if A B = B A, then (A B)^n = A^n B^n for ALL n : Nat
    (exact zero-error Lie-Trotter product formula for commuting Hamiltonians!),
  - Exact commutator antisymmetry [A, B] = -[B, A] and universal trace vanishing tr([A, B]) = 0!
-/

namespace D4DiscreteTrotterLieProductExactCommutingCaseBridge

structure M2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

private theorem M2.ext {x y : M2}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; rw [ha, hb, hc, hd]

def M2.id : M2 := ⟨1, 0, 0, 1⟩
def M2.add (x y : M2) : M2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def M2.sub (x y : M2) : M2 := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
def M2.neg (x : M2) : M2 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def M2.mul (x y : M2) : M2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def M2.tr (x : M2) : Int := x.a + x.d
def M2.comm (x y : M2) : M2 := M2.sub (M2.mul x y) (M2.mul y x)

def M2.pow (A : M2) : Nat → M2
  | 0 => M2.id
  | n + 1 => M2.mul A (M2.pow A n)

private theorem M2.mul_assoc (A B C : M2) :
    M2.mul (M2.mul A B) C = M2.mul A (M2.mul B C) := by
  cases A; cases B; cases C
  apply M2.ext <;> simp only [M2.mul, Int.mul_add, Int.add_mul, Int.mul_assoc] <;> omega

private theorem M2.comm_pow_right (A B : M2) (h : M2.mul A B = M2.mul B A) (n : Nat) :
    M2.mul (M2.pow A n) B = M2.mul B (M2.pow A n) := by
  induction n with
  | zero =>
    cases B
    apply M2.ext <;> simp only [M2.pow, M2.mul, M2.id, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero, Int.add_zero, Int.zero_add]
  | succ k ih =>
    simp only [M2.pow]
    rw [M2.mul_assoc, ih, ← M2.mul_assoc, h, M2.mul_assoc]

/-- Theorem 1: Exact commutator antisymmetry [A, B] = -[B, A] and universal trace vanishing
    tr([A, B]) = 0 for ALL A, B ∈ M_2(Z)! -/
theorem m2_commutator_antisym_and_traceless (A B : M2) :
    (M2.comm A B = M2.neg (M2.comm B A)) ∧ (M2.tr (M2.comm A B) = 0) := by
  cases A with
  | mk a1 b1 c1 d1 =>
    cases B with
    | mk a2 b2 c2 d2 =>
      constructor
      · apply M2.ext <;> simp only [M2.comm, M2.sub, M2.neg, M2.mul] <;> omega
      · simp only [M2.tr, M2.comm, M2.sub, M2.mul]
        rw [Int.mul_comm a2 a1, Int.mul_comm b2 c1, Int.mul_comm c2 b1, Int.mul_comm d2 d1]
        omega

/-- Theorem 2: Exact non-commuting binomial defect:
    (A + B)^2 - (A^2 + (A B + A B) + B^2) = [B, A] for ALL A, B ∈ M_2(Z)! -/
theorem m2_binomial_square_commutator_defect (A B : M2) :
    M2.sub (M2.mul (M2.add A B) (M2.add A B))
           (M2.add (M2.add (M2.mul A A) (M2.add (M2.mul A B) (M2.mul A B))) (M2.mul B B)) =
    M2.comm B A := by
  cases A; cases B
  apply M2.ext <;> simp only [M2.sub, M2.add, M2.mul, M2.comm, Int.mul_add, Int.add_mul] <;> omega

/-- Theorem 3: Exact Zero-Error Lie-Trotter Power Product for commuting operators:
    if A * B = B * A, then (A * B)^n = A^n * B^n for ALL n : Nat! -/
theorem m2_commuting_trotter_power_exact (A B : M2) (h : M2.mul A B = M2.mul B A) (n : Nat) :
    M2.pow (M2.mul A B) n = M2.mul (M2.pow A n) (M2.pow B n) := by
  induction n with
  | zero =>
    apply M2.ext <;> rfl
  | succ k ih =>
    simp only [M2.pow]
    rw [ih, M2.mul_assoc A B, ← M2.mul_assoc B (M2.pow A k),
        ← M2.comm_pow_right A B h k, M2.mul_assoc (M2.pow A k) B, ← M2.mul_assoc A]

end D4DiscreteTrotterLieProductExactCommutingCaseBridge
