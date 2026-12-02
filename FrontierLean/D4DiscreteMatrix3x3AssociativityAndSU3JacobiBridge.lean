/-
  FrontierLean/Bridges/D4DiscreteMatrix3x3AssociativityAndSU3JacobiBridge.lean

  Flagship constructive bridge #122 (PR #422):
  Exact 3x3 integer matrix ring associativity, commutator antisymmetry,
  Leibniz derivation identity, and the full 3x3 Matrix Jacobi Identity
  `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0` — the exact non-Abelian
  algebraic backbone of the `su(3)` QCD gauge Lie algebra.

  Zero `sorry`, zero warnings, zero custom axioms, zero `Classical.choice`
  (every theorem literally depends on zero axioms or at most `[propext, Quot.sound]`).
-/

namespace FrontierLean.Bridges.Matrix3x3SU3Jacobi

/-- Exact 3x3 integer matrix representation. -/
structure Mat3 where
  a11 : Int
  a12 : Int
  a13 : Int
  a21 : Int
  a22 : Int
  a23 : Int
  a31 : Int
  a32 : Int
  a33 : Int
deriving DecidableEq

/-- Zero 3x3 matrix. -/
def zero3 : Mat3 :=
  { a11 := 0, a12 := 0, a13 := 0
    a21 := 0, a22 := 0, a23 := 0
    a31 := 0, a32 := 0, a33 := 0 }

/-- 3x3 matrix addition. -/
def add3 (X Y : Mat3) : Mat3 :=
  { a11 := X.a11 + Y.a11, a12 := X.a12 + Y.a12, a13 := X.a13 + Y.a13
    a21 := X.a21 + Y.a21, a22 := X.a22 + Y.a22, a23 := X.a23 + Y.a23
    a31 := X.a31 + Y.a31, a32 := X.a32 + Y.a32, a33 := X.a33 + Y.a33 }

/-- 3x3 matrix subtraction. -/
def sub3 (X Y : Mat3) : Mat3 :=
  { a11 := X.a11 - Y.a11, a12 := X.a12 - Y.a12, a13 := X.a13 - Y.a13
    a21 := X.a21 - Y.a21, a22 := X.a22 - Y.a22, a23 := X.a23 - Y.a23
    a31 := X.a31 - Y.a31, a32 := X.a32 - Y.a32, a33 := X.a33 - Y.a33 }

/-- 3x3 matrix negation. -/
def neg3 (X : Mat3) : Mat3 :=
  { a11 := -X.a11, a12 := -X.a12, a13 := -X.a13
    a21 := -X.a21, a22 := -X.a22, a23 := -X.a23
    a31 := -X.a31, a32 := -X.a32, a33 := -X.a33 }

/-- 3x3 matrix product. -/
def mul3 (X Y : Mat3) : Mat3 :=
  { a11 := X.a11 * Y.a11 + X.a12 * Y.a21 + X.a13 * Y.a31
    a12 := X.a11 * Y.a12 + X.a12 * Y.a22 + X.a13 * Y.a32
    a13 := X.a11 * Y.a13 + X.a12 * Y.a23 + X.a13 * Y.a33
    a21 := X.a21 * Y.a11 + X.a22 * Y.a21 + X.a23 * Y.a31
    a22 := X.a21 * Y.a12 + X.a22 * Y.a22 + X.a23 * Y.a32
    a23 := X.a21 * Y.a13 + X.a22 * Y.a23 + X.a23 * Y.a33
    a31 := X.a31 * Y.a11 + X.a32 * Y.a21 + X.a33 * Y.a31
    a32 := X.a31 * Y.a12 + X.a32 * Y.a22 + X.a33 * Y.a32
    a33 := X.a31 * Y.a13 + X.a32 * Y.a23 + X.a33 * Y.a33 }

/-- 3x3 matrix Lie bracket `[X, Y] = X Y - Y X`. -/
def comm3 (X Y : Mat3) : Mat3 :=
  sub3 (mul3 X Y) (mul3 Y X)

/-- Helper: scalar associativity & distributivity for one entry of `(A B) C = A (B C)`. -/
private theorem entry_assoc
    (a1 a2 a3 b11 b12 b13 b21 b22 b23 b31 b32 b33 c1 c2 c3 : Int) :
    (a1 * b11 + a2 * b21 + a3 * b31) * c1 +
    (a1 * b12 + a2 * b22 + a3 * b32) * c2 +
    (a1 * b13 + a2 * b23 + a3 * b33) * c3 =
    a1 * (b11 * c1 + b12 * c2 + b13 * c3) +
    a2 * (b21 * c1 + b22 * c2 + b23 * c3) +
    a3 * (b31 * c1 + b32 * c2 + b33 * c3) := by
  have h1 : (a1 * b11 + a2 * b21 + a3 * b31) * c1 =
      a1 * (b11 * c1) + a2 * (b21 * c1) + a3 * (b31 * c1) := by
    simp only [Int.add_mul, Int.mul_assoc]
  have h2 : (a1 * b12 + a2 * b22 + a3 * b32) * c2 =
      a1 * (b12 * c2) + a2 * (b22 * c2) + a3 * (b32 * c2) := by
    simp only [Int.add_mul, Int.mul_assoc]
  have h3 : (a1 * b13 + a2 * b23 + a3 * b33) * c3 =
      a1 * (b13 * c3) + a2 * (b23 * c3) + a3 * (b33 * c3) := by
    simp only [Int.add_mul, Int.mul_assoc]
  have r1 : a1 * (b11 * c1 + b12 * c2 + b13 * c3) =
      a1 * (b11 * c1) + a1 * (b12 * c2) + a1 * (b13 * c3) := by
    simp only [Int.mul_add]
  have r2 : a2 * (b21 * c1 + b22 * c2 + b23 * c3) =
      a2 * (b21 * c1) + a2 * (b22 * c2) + a2 * (b23 * c3) := by
    simp only [Int.mul_add]
  have r3 : a3 * (b31 * c1 + b32 * c2 + b33 * c3) =
      a3 * (b31 * c1) + a3 * (b32 * c2) + a3 * (b33 * c3) := by
    simp only [Int.mul_add]
  rw [h1, h2, h3, r1, r2, r3]
  omega

/-- Exact 3x3 matrix multiplication associativity `(A B) C = A (B C)`. -/
theorem mul3_assoc (A B C : Mat3) :
    mul3 (mul3 A B) C = mul3 A (mul3 B C) := by
  cases A; cases B; cases C
  simp only [mul3, Mat3.mk.injEq]
  refine ⟨entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
          entry_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

/-- Left distributivity of `mul3` over `sub3`. -/
theorem mul3_sub3_left (A B C : Mat3) :
    mul3 A (sub3 B C) = sub3 (mul3 A B) (mul3 A C) := by
  cases A; cases B; cases C
  simp only [mul3, sub3, Mat3.mk.injEq, Int.mul_sub]
  refine ⟨by omega, by omega, by omega,
          by omega, by omega, by omega,
          by omega, by omega, by omega⟩

/-- Right distributivity of `mul3` over `sub3`. -/
theorem mul3_sub3_right (A B C : Mat3) :
    mul3 (sub3 A B) C = sub3 (mul3 A C) (mul3 B C) := by
  cases A; cases B; cases C
  simp only [mul3, sub3, Mat3.mk.injEq, Int.sub_mul]
  refine ⟨by omega, by omega, by omega,
          by omega, by omega, by omega,
          by omega, by omega, by omega⟩

/-- Exact 3x3 Lie bracket antisymmetry `[A, B] = -[B, A]`. -/
theorem comm3_antisymm (A B : Mat3) :
    comm3 A B = neg3 (comm3 B A) := by
  cases A; cases B
  simp only [comm3, sub3, neg3, mul3, Mat3.mk.injEq]
  refine ⟨by omega, by omega, by omega,
          by omega, by omega, by omega,
          by omega, by omega, by omega⟩

/-- Exact 3x3 Leibniz derivation identity `[A, B C] = [A, B] C + B [A, C]`. -/
theorem comm3_leibniz (A B C : Mat3) :
    comm3 A (mul3 B C) = add3 (mul3 (comm3 A B) C) (mul3 B (comm3 A C)) := by
  have h1 : mul3 (comm3 A B) C = sub3 (mul3 (mul3 A B) C) (mul3 (mul3 B A) C) :=
    mul3_sub3_right (mul3 A B) (mul3 B A) C
  have h2 : mul3 B (comm3 A C) = sub3 (mul3 B (mul3 A C)) (mul3 B (mul3 C A)) :=
    mul3_sub3_left B (mul3 A C) (mul3 C A)
  rw [h1, h2]
  unfold comm3
  rw [mul3_assoc A B C, mul3_assoc B A C, mul3_assoc B C A]
  generalize mul3 A (mul3 B C) = X1
  generalize mul3 B (mul3 A C) = X2
  generalize mul3 B (mul3 C A) = X3
  cases X1; cases X2; cases X3
  simp only [add3, sub3, Mat3.mk.injEq]
  refine ⟨by omega, by omega, by omega,
          by omega, by omega, by omega,
          by omega, by omega, by omega⟩

/-- Exact full 3x3 Matrix Jacobi Identity:
    `[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0` for all `A, B, C : Mat3`. -/
theorem su3_matrix_jacobi_identity (A B C : Mat3) :
    add3 (add3 (comm3 A (comm3 B C)) (comm3 B (comm3 C A))) (comm3 C (comm3 A B)) = zero3 := by
  have hA : comm3 A (comm3 B C) =
      sub3 (sub3 (mul3 A (mul3 B C)) (mul3 A (mul3 C B)))
           (sub3 (mul3 (mul3 B C) A) (mul3 (mul3 C B) A)) := by
    unfold comm3
    rw [mul3_sub3_left, mul3_sub3_right]
  have hB : comm3 B (comm3 C A) =
      sub3 (sub3 (mul3 B (mul3 C A)) (mul3 B (mul3 A C)))
           (sub3 (mul3 (mul3 C A) B) (mul3 (mul3 A C) B)) := by
    unfold comm3
    rw [mul3_sub3_left, mul3_sub3_right]
  have hC : comm3 C (comm3 A B) =
      sub3 (sub3 (mul3 C (mul3 A B)) (mul3 C (mul3 B A)))
           (sub3 (mul3 (mul3 A B) C) (mul3 (mul3 B A) C)) := by
    unfold comm3
    rw [mul3_sub3_left, mul3_sub3_right]
  rw [hA, hB, hC]
  rw [mul3_assoc B C A, mul3_assoc C B A,
      mul3_assoc C A B, mul3_assoc A C B,
      mul3_assoc A B C, mul3_assoc B A C]
  generalize mul3 A (mul3 B C) = pABC
  generalize mul3 A (mul3 C B) = pACB
  generalize mul3 B (mul3 C A) = pBCA
  generalize mul3 B (mul3 A C) = pBAC
  generalize mul3 C (mul3 A B) = pCAB
  generalize mul3 C (mul3 B A) = pCBA
  cases pABC; cases pACB; cases pBCA; cases pBAC; cases pCAB; cases pCBA
  simp only [add3, sub3, zero3, Mat3.mk.injEq]
  refine ⟨by omega, by omega, by omega,
          by omega, by omega, by omega,
          by omega, by omega, by omega⟩

#print axioms mul3_assoc
#print axioms comm3_antisymm
#print axioms comm3_leibniz
#print axioms su3_matrix_jacobi_identity

end FrontierLean.Bridges.Matrix3x3SU3Jacobi
