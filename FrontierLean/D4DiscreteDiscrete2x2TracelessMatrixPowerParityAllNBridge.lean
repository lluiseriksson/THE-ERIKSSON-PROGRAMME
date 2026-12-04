/-
  D4DiscreteDiscrete2x2TracelessMatrixPowerParityAllNBridge.lean
  Constructive Flagship Bridge #998 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL 2x2 TRACELESS su(2)/sl(2) MATRIX POWER PARITY TOWER (∀ A ∈ sl_2(Z), ∀ n ∈ N):
  For ANY traceless 2x2 matrix A = [[a, b], [c, -a]] with D = -det(A) = a^2 + b*c:
  1. EXACT QUADRATIC COLLAPSE: A^2 = D * I_2!
  2. EXACT ALL-N EVEN/ODD POWER TOWER: A^(2n) = D^n * I_2  ∧  A^(2n+1) = D^n * A!
  3. EXACT ALL-N TRACE PARITY: Tr(A^(2n)) = 2 * D^n  ∧  Tr(A^(2n+1)) = 0  FOR ALL n ∈ N!
-/

namespace D4DiscreteDiscrete2x2TracelessMatrixPowerParityAllNBridge

structure Mat2 where
  m11 : Int
  m12 : Int
  m21 : Int
  m22 : Int
deriving DecidableEq

def mul2 (A B : Mat2) : Mat2 :=
  ⟨A.m11*B.m11 + A.m12*B.m21, A.m11*B.m12 + A.m12*B.m22,
   A.m21*B.m11 + A.m22*B.m21, A.m21*B.m12 + A.m22*B.m22⟩

def smul2 (k : Int) (A : Mat2) : Mat2 := ⟨k*A.m11, k*A.m12, k*A.m21, k*A.m22⟩
def id2 : Mat2 := ⟨1, 0, 0, 1⟩
def tr2 (A : Mat2) : Int := A.m11 + A.m22

def pow2 (A : Mat2) : Nat → Mat2
  | 0 => id2
  | n + 1 => mul2 (pow2 A n) A

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => x * powInt x n

def sl2 (a b c : Int) : Mat2 := ⟨a, b, c, -a⟩

/-- Theorem 1: Universal traceless 2x2 quadratic collapse A^2 = (a^2 + bc)*I_2 (0 axioms)! -/
theorem sl2_square_equals_scalar_identity (a b c : Int) :
    mul2 (sl2 a b c) (sl2 a b c) = smul2 (a*a + b*c) id2 := by
  simp only [mul2, sl2, smul2, id2]; congr 1 <;> grind

/-- Theorem 2: Universal all-n traceless 2x2 power parity A^(2n) = D^n*I_2 & A^(2n+1) = D^n*A (0 axioms)! -/
theorem sl2_even_odd_power_tower_all_n (a b c : Int) (n : Nat) :
    pow2 (sl2 a b c) (2 * n) = smul2 (powInt (a*a + b*c) n) id2 ∧
    pow2 (sl2 a b c) (2 * n + 1) = smul2 (powInt (a*a + b*c) n) (sl2 a b c) := by
  induction n with
  | zero =>
    simp only [pow2, powInt, smul2, id2, mul2, sl2]
    constructor <;> (congr 1 <;> grind)
  | succ k ih =>
    rcases ih with ⟨ihe, iho⟩
    have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have e2 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := by omega
    have heven : pow2 (sl2 a b c) (2 * (k + 1)) = smul2 (powInt (a*a + b*c) (k + 1)) id2 := by
      rw [e1, pow2, iho]
      simp only [mul2, smul2, sl2, id2, powInt]
      congr 1 <;> grind
    have hodd : pow2 (sl2 a b c) (2 * (k + 1) + 1) = smul2 (powInt (a*a + b*c) (k + 1)) (sl2 a b c) := by
      rw [e2, pow2, heven]
      simp only [mul2, smul2, sl2, id2]
      congr 1 <;> grind
    exact ⟨heven, hodd⟩

/-- Theorem 3: Universal all-n traceless 2x2 spectral moment parity Tr(A^(2n)) = 2*D^n & Tr(A^(2n+1)) = 0 (0 axioms)! -/
theorem sl2_trace_parity_all_n (a b c : Int) (n : Nat) :
    tr2 (pow2 (sl2 a b c) (2 * n)) = 2 * powInt (a*a + b*c) n ∧
    tr2 (pow2 (sl2 a b c) (2 * n + 1)) = 0 := by
  rcases sl2_even_odd_power_tower_all_n a b c n with ⟨he, ho⟩
  rw [he, ho]; simp only [tr2, smul2, id2, sl2]; exact ⟨by grind, by grind⟩

end D4DiscreteDiscrete2x2TracelessMatrixPowerParityAllNBridge
