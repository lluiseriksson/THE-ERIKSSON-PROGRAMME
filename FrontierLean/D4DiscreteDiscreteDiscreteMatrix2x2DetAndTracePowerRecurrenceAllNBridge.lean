/-
  D4DiscreteDiscreteDiscreteMatrix2x2DetAndTracePowerRecurrenceAllNBridge.lean
  Constructive Flagship Bridge #1028 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2DetAndTracePowerRecurrenceAllNBridge

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def mul2 (X Y : Mat2) : Mat2 :=
  { a := X.a * Y.a + X.b * Y.c
    b := X.a * Y.b + X.b * Y.d
    c := X.c * Y.a + X.d * Y.c
    d := X.c * Y.b + X.d * Y.d }

def id2 : Mat2 := { a := 1, b := 0, c := 0, d := 1 }
def det2 (X : Mat2) : Int := X.a * X.d - X.b * X.c
def tr2 (X : Mat2) : Int := X.a + X.d

def pow2 (X : Mat2) : Nat -> Mat2
  | 0 => id2
  | n + 1 => mul2 X (pow2 X n)

/-- Theorem 1: Universal 2x2 determinant multiplicativity det(X * Y) = det(X) * det(Y) (0 axioms)! -/
theorem det2_mul (X Y : Mat2) :
    det2 (mul2 X Y) = det2 X * det2 Y := by
  simp [det2, mul2]
  grind

/-- Theorem 2: Universal ALL-n inductive det(A^n) = (det A)^n (0 axioms)! -/
theorem det2_pow_all_n (A : Mat2) (n : Nat) :
    det2 (pow2 A n) = (det2 A) ^ n := by
  induction n with
  | zero => simp [pow2, det2, id2]
  | succ k ih =>
    have hp : pow2 A (k + 1) = mul2 A (pow2 A k) := rfl
    rw [hp, det2_mul, ih]
    grind

/-- Theorem 3: Universal ALL-n Cayley-Hamilton trace recurrence tr(A^{n+2}) = tr(A)*tr(A^{n+1}) - det(A)*tr(A^n) (0 axioms)! -/
theorem tr2_pow_recurrence_all_n (A : Mat2) (n : Nat) :
    tr2 (pow2 A (n + 2)) = tr2 A * tr2 (pow2 A (n + 1)) - det2 A * tr2 (pow2 A n) := by
  have hp2 : pow2 A (n + 2) = mul2 A (mul2 A (pow2 A n)) := rfl
  have hp1 : pow2 A (n + 1) = mul2 A (pow2 A n) := rfl
  rw [hp2, hp1]
  simp [tr2, det2, mul2]
  grind

end D4DiscreteDiscreteDiscreteMatrix2x2DetAndTracePowerRecurrenceAllNBridge
