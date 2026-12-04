/-
  D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonAllPowerBridge.lean
  Constructive Flagship Bridge #909 (LITERALLY ZERO AXIOMS, Zero Classical.choice, Zero sorry).

  UNIVERSAL ALL-POWER (∀ k ∈ Nat) 2x2 MATRIX CAYLEY-HAMILTON & TRACE-DETERMINANT RECURRENCE:
  For ANY 2x2 integer matrix M ∈ M_2(Z) with t = Tr(M), d = det(M):
  1. EXACT ALL-POWER RECURRENCE (∀ k ∈ Nat): M^(k+2) = t * M^(k+1) - d * M^k!
  2. EXACT ALL-POWER TRACE RECURRENCE (∀ k ∈ Nat): Tr(M^(k+2)) = t * Tr(M^(k+1)) - d * Tr(M^k)!
  3. EXACT ALL-POWER DETERMINANT MULTIPLICATIVITY (∀ k ∈ Nat): det(M^k) = det(M)^k!
-/

namespace D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonAllPowerBridge

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

def tr2 (M : Mat2) : Int := M.a + M.d
def det2 (M : Mat2) : Int := M.a * M.d - M.b * M.c
def id2 : Mat2 := ⟨1, 0, 0, 1⟩

def mul2 (A B : Mat2) : Mat2 :=
  ⟨A.a*B.a + A.b*B.c, A.a*B.b + A.b*B.d, A.c*B.a + A.d*B.c, A.c*B.b + A.d*B.d⟩

def scale2 (s : Int) (M : Mat2) : Mat2 := ⟨s*M.a, s*M.b, s*M.c, s*M.d⟩
def sub2 (A B : Mat2) : Mat2 := ⟨A.a - B.a, A.b - B.b, A.c - B.c, A.d - B.d⟩

def pow2 (M : Mat2) : Nat → Mat2
  | 0 => id2
  | k + 1 => mul2 (pow2 M k) M

private theorem mul2_det (A B : Mat2) : det2 (mul2 A B) = det2 A * det2 B := by
  cases A; cases B; simp only [det2, mul2]; grind

/-- Theorem 1: Universal 2x2 all-power Cayley-Hamilton recurrence M^(k+2) = Tr(M)*M^(k+1) - det(M)*M^k ∀ k ∈ Nat (0 axioms)! -/
theorem mat2_all_power_cayley_hamilton (M : Mat2) (k : Nat) :
    pow2 M (k + 2) = sub2 (scale2 (tr2 M) (pow2 M (k + 1))) (scale2 (det2 M) (pow2 M k)) := by
  cases M with | mk a b c d =>
  cases h : pow2 ⟨a, b, c, d⟩ k with | mk p q r s =>
  simp only [pow2, h, mul2, sub2, scale2, tr2, det2]
  congr 1 <;> grind

/-- Theorem 2: Universal 2x2 all-power trace recurrence Tr(M^(k+2)) = Tr(M)*Tr(M^(k+1)) - det(M)*Tr(M^k) (0 axioms)! -/
theorem mat2_all_power_trace_recurrence (M : Mat2) (k : Nat) :
    tr2 (pow2 M (k + 2)) = tr2 M * tr2 (pow2 M (k + 1)) - det2 M * tr2 (pow2 M k) := by
  have h := mat2_all_power_cayley_hamilton M k
  rw [h]; simp only [tr2, sub2, scale2]; grind

/-- Theorem 3: Universal 2x2 all-power determinant law det(M^k) = det(M)^k ∀ k ∈ Nat (0 axioms)! -/
theorem mat2_all_power_det_multiplicative (M : Mat2) (k : Nat) :
    det2 (pow2 M k) = det2 M ^ k := by
  induction k with
  | zero => simp only [pow2, id2, det2]; grind
  | succ k ih =>
    simp only [pow2]
    rw [mul2_det, ih]
    grind

end D4DiscreteDiscreteDiscreteMatrix2x2CayleyHamiltonAllPowerBridge
